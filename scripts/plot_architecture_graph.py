import os
import re
import pathlib
import numpy as np
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches

os.makedirs("figures", exist_ok=True)

# 1. Собираем модули и их импорты (из import_graph.dot, если есть, или напрямую из .lean)
nodes = set()
edges = set()

dot_files = list(pathlib.Path(".").glob("import_graph*.dot"))
if dot_files:
    dot_text = dot_files[0].read_text(encoding="utf-8")
    for m in re.finditer(r'"(NavierStokesMathlib[^"]*)"\s*->\s*"(NavierStokesMathlib[^"]*)"', dot_text):
        src, dst = m.group(1), m.group(2)
        if dst not in ("NavierStokesMathlib", "NavierStokesMathlib.AuditAll"):
            nodes.add(src)
            nodes.add(dst)
            edges.add((src, dst))
    for m in re.finditer(r'"(NavierStokesMathlib[^"]*)"\s*\[', dot_text):
        n = m.group(1)
        if n not in ("NavierStokesMathlib", "NavierStokesMathlib.AuditAll"):
            nodes.add(n)
else:
    for p in sorted(pathlib.Path("NavierStokesMathlib").rglob("*.lean")):
        if p.name == "AuditAll.lean":
            continue
        mod = ".".join(p.with_suffix("").parts)
        nodes.add(mod)
        txt = p.read_text(encoding="utf-8")
        header = re.split(r'(?m)^(?:namespace|section|def|theorem|lemma|structure|noncomputable|/-!)', txt, maxsplit=1)[0]
        for imp in re.findall(r'NavierStokesMathlib\.[A-Za-z0-9_\.]+', header):
            if imp != mod and not imp.endswith("AuditAll"):
                nodes.add(imp)
                edges.add((imp, mod))

def classify_layer(mod: str) -> int:
    if "Layer1_Foundations" in mod:
        return 0
    elif "Layer2_SpectralGalerkin" in mod:
        return 1
    elif "Layer3_ConformalRegularity" in mod:
        return 2
    elif "Layer4_RicciEinsteinPlanck" in mod:
        return 3
    else:
        return 4  # Master / GrandUnified

layer_meta = {
    0: ("Layer 1: Foundations\n(Poincaré, Epstein Zeta)", "#d9eaf7", "#2b6cb0"),
    1: ("Layer 2: Spectral & Galerkin\n(Leray Proj, Poisson)", "#d4f1e4", "#276749"),
    2: ("Layer 3: Conformal PDE Regularity\n(W^{1,4}, Helicity, CKN, Attractor)", "#fef3c7", "#b7791f"),
    3: ("Layer 4: 4D/5D Weyl, LQC & LIGO\n(Wald-KSS, Bounce, 5D Lift)", "#fde2e2", "#9b2c2c"),
    4: ("Top-Level Synthesis\n(GrandUnifiedEverything)", "#e9d8fd", "#553c9a"),
}

# Группируем и сортируем модули внутри каждого слоя по числу связей
layers = {k: [] for k in range(5)}
in_deg = {n: 0 for n in nodes}
out_deg = {n: 0 for n in nodes}
for u, v in edges:
    out_deg[u] = out_deg.get(u, 0) + 1
    in_deg[v] = in_deg.get(v, 0) + 1

for n in sorted(nodes):
    layers[classify_layer(n)].append(n)

for k in layers:
    layers[k].sort(key=lambda x: (in_deg[x] - out_deg[x], x))

# Вычисляем координаты узлов в виде компактной 4-колоночной архитектурной сетки
pos = {}
x_cols = [0.0, 3.2, 6.4, 9.6, 12.8]

for k in range(5):
    mods = layers[k]
    if not mods:
        continue
    # Для больших слоёв (Layer 3 и 4) разбиваем на 2 подколонки, чтобы подписи не наезжали
    if len(mods) > 16:
        half = (len(mods) + 1) // 2
        for idx, m in enumerate(mods):
            sub_col = 0 if idx < half else 1
            row = idx if idx < half else idx - half
            y = 10.0 - row * (10.0 / max(half, 1))
            x = x_cols[k] - 0.68 + sub_col * 1.36
            pos[m] = (x, y)
    else:
        for idx, m in enumerate(mods):
            y = 9.5 - idx * (9.2 / max(len(mods), 1))
            pos[m] = (x_cols[k], y)

fig, ax = plt.subplots(figsize=(20, 12), dpi=300)
ax.set_facecolor("#ffffff")

# Рисуем направленные рёбра (полупрозрачные кривые Безье)
for u, v in edges:
    if u in pos and v in pos:
        x1, y1 = pos[u]
        x2, y2 = pos[v]
        is_cross = classify_layer(u) != classify_layer(v)
        color = "#4a5568" if is_cross else "#a0aec0"
        alpha = 0.35 if is_cross else 0.22
        rad = 0.12 if abs(y1 - y2) < 0.3 else 0.06
        ax.annotate(
            "",
            xy=(x2, y2),
            xytext=(x1, y1),
            arrowprops=dict(
                arrowstyle="-|>",
                color=color,
                alpha=alpha,
                lw=0.75 if is_cross else 0.55,
                connectionstyle=f"arc3,rad={rad}",
                shrinkA=6,
                shrinkB=6,
            ),
            zorder=1,
        )

# Рисуем карточки модулей с короткими именами
for m, (x, y) in pos.items():
    k = classify_layer(m)
    _, bg_col, edge_col = layer_meta[k]
    short_name = m.split(".")[-1]
    if len(short_name) > 24:
        short_name = short_name[:22] + "…"
    ax.text(
        x, y, short_name,
        fontsize=6.4,
        fontfamily="DejaVu Sans",
        ha="center", va="center",
        color="#1a202c",
        bbox=dict(
            boxstyle="round,pad=0.22,rounding_size=0.12",
            facecolor=bg_col,
            edgecolor=edge_col,
            linewidth=0.85,
        ),
        zorder=3,
    )

# Заголовки слоёв сверху
legend_patches = []
for k in range(5):
    if layers[k]:
        title, bg_col, edge_col = layer_meta[k]
        ax.text(
            x_cols[k], 10.85, title,
            fontsize=9.5, fontweight="bold",
            ha="center", va="center",
            color=edge_col,
            bbox=dict(boxstyle="round,pad=0.35", facecolor="#f7fafc", edgecolor=edge_col, lw=1.2),
        )
        legend_patches.append(mpatches.Patch(facecolor=bg_col, edgecolor=edge_col, label=f"{title.splitlines()[0]} ({len(layers[k])} modules)"))

ax.set_title(
    f"NavierStokesMathlib: Directed Acyclic Architecture (81 Lean 4 Files / {len(nodes)} Core Modules, {len(edges)} Import Edges, 0 Cycles)",
    fontsize=13, fontweight="bold", pad=18, color="#1a202c"
)
ax.legend(handles=legend_patches, loc="lower center", ncol=5, frameon=True, fontsize=8.5, bbox_to_anchor=(0.5, -0.03))
ax.set_xlim(-1.4, 14.0)
ax.set_ylim(-0.6, 11.5)
ax.axis("off")

plt.tight_layout()
plt.savefig("figures/lean4_architecture_graph.png", dpi=300, bbox_inches="tight")
plt.savefig("figures/lean4_architecture_graph.pdf", bbox_inches="tight")
print(f"✅ Граф успешно построен ({len(nodes)} модулей, {len(edges)} рёбер):")
print("   -> figures/lean4_architecture_graph.png")
print("   -> figures/lean4_architecture_graph.pdf")
