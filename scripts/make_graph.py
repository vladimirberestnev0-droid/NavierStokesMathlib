import re
from pathlib import Path

files = [Path("NavierStokesMathlib.lean")] + sorted(Path("NavierStokesMathlib").rglob("*.lean"))
mods = {".".join(f.with_suffix("").parts): f for f in files if f.exists()}

cols = {
    "Layer1": "#dbeafe",
    "Layer2": "#dcfce7",
    "Layer3": "#fef3c7",
    "Layer4": "#fce7f3",
}

out = [
    "digraph NavierStokesMathlib {",
    "  rankdir=BT;",
    '  node [shape=box, style="rounded,filled", fontname="Arial", fontsize=10];',
    '  edge [color="#64748b", arrowsize=0.7];',
]

edges_count = 0
for m, f in mods.items():
    color = next((v for k, v in cols.items() if k in m), "#e0e7ff")
    label = m.replace("NavierStokesMathlib.", "")
    out.append(f'  "{m}" [label="{label}", fillcolor="{color}"];')
    text = f.read_text(encoding="utf-8")
    for imp in re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", text, re.M):
        if imp in mods:
            out.append(f'  "{imp}" -> "{m}";')
            edges_count += 1

out.append("}")
Path("deps.dot").write_text("\n".join(out), encoding="utf-8")
print(f"Готово! Модулей: {len(mods)}, рёбер: {edges_count}")
