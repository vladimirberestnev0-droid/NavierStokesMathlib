import json
import subprocess
import sys
from pathlib import Path

print("=== 1. АУДИТ ГРАФА ЗАВИСИМОСТЕЙ И 'СИРОТСКИХ' МОДУЛЕЙ ===")
lean_files = sorted(Path("NavierStokesMathlib").rglob("*.lean"))
imported_modules = set()
all_modules = {}

for f in lean_files:
    mod_name = ".".join(f.with_suffix("").parts)
    all_modules[mod_name] = f
    txt = f.read_text(encoding="utf-8")
    for line in txt.splitlines():
        line = line.strip()
        if line.startswith("import NavierStokesMathlib."):
            imp = line.split()[1]
            if f.name not in ("AuditAll.lean", "NavierStokesMathlib.lean"):
                imported_modules.add(imp)

orphans = [
    m for m, f in all_modules.items()
    if m not in imported_modules and f.name not in ("GrandUnifiedEverything.lean", "AuditAll.lean")
]
print(f"Всего модулей в NavierStokesMathlib/: {len(all_modules)}")
print(f"Модули, не импортированные в GrandUnifiedEverything (или другие модули): {len(orphans)}")
for o in orphans:
    print(f"  - {o}")

print("\n=== 2. ПОИСК ОСТАВШИХСЯ 'Try this:' / WARNING В LEAN ===")
res = subprocess.run(["lake", "build"], capture_output=True, text=True, encoding="utf-8")
warnings = [l for l in (res.stdout + res.stderr).splitlines() if "warning:" in l.lower() or "try this:" in l.lower()]
print(f"Предупреждений компилятора Lean 4: {len(warnings)}")
for w in warnings[:10]:
    print(f"  ! {w}")

print("\n=== 3. ПРОВЕРКА СБОРКИ АРХИВА ДЛЯ ARXIV (main.tex + figures) ===")
tex = Path("main.tex").read_text(encoding="utf-8")
import re
figs = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", tex)
for fg in figs:
    exists = Path(fg).exists()
    print(f"  График {fg}: {'OK' if exists else 'ОТСУТСТВУЕТ!'}")

print("\n=== 4. ФУНКЦИОНАЛЬНЫЙ ПРОГОН ПРИКЛАДНЫХ ИНСТРУМЕНТОВ ===")
tools_to_run = [
    "cfd_stabilizer/fast_crash_test.py",
    "cfl_codegen/verified_cfl_codegen.py",
    "singularity_monitor/vorticity_monitor.py",
    "uv_closure_benchmark/uv_auditor.py",
]
for tool in tools_to_run:
    if Path(tool).exists():
        r = subprocess.run([sys.executable, tool], capture_output=True, text=True, encoding="utf-8")
        status = "PASS" if r.returncode == 0 else f"FAIL (code {r.returncode})"
        print(f"  {tool}: {status}")
        if r.returncode != 0:
            print(r.stderr[:300])