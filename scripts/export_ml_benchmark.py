import os
import re
import json
import pathlib

ROOT_DIR = pathlib.Path("NavierStokesMathlib")
OUT_DIR = pathlib.Path("benchmark")
OUT_DIR.mkdir(exist_ok=True)

DECL_PATTERN = re.compile(
    r'(?m)^[ \t]*(?:@\[[^\]]+\]\s*)*(?:private\s+|protected\s+)?(theorem|lemma)\s+([A-Za-z0-9_\'\.]+)'
)

def detect_layer(rel_path: str) -> str:
    if "Layer1_Foundations" in rel_path:
        return "Layer1_Foundations"
    elif "Layer2_SpectralGalerkin" in rel_path:
        return "Layer2_SpectralGalerkin"
    elif "Layer3_ConformalRegularity" in rel_path:
        return "Layer3_ConformalRegularity"
    elif "Layer4_RicciEinsteinPlanck" in rel_path:
        return "Layer4_RicciEinsteinPlanck"
    elif "GrandUnifiedEverything" in rel_path:
        return "Master_GrandUnified"
    return "Core_Auxiliary"

def extract_declarations_from_file(filepath: pathlib.Path):
    text = filepath.read_text(encoding="utf-8")
    rel_path = filepath.as_posix()
    layer = detect_layer(rel_path)

    # Извлекаем импорты модуля
    imports = re.findall(r'(?m)^import\s+([A-Za-z0-9_\.]+)', text)

    # Извлекаем текущий namespace
    ns_match = re.search(r'(?m)^namespace\s+([A-Za-z0-9_\.]+)', text)
    namespace = ns_match.group(1) if ns_match else ""

    matches = list(DECL_PATTERN.finditer(text))
    records = []

    for idx, m in enumerate(matches):
        kind = m.group(1)
        name = m.group(2)
        start_pos = m.start()
        end_pos = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)

        # Обрезаем служебные директивы в конце файла (#print axioms, #eval, end namespace)
        chunk = text[start_pos:end_pos]
        chunk = re.split(r'(?m)^(?:#print|#check|#eval|end\s+[A-Za-z0-9_\.]+)', chunk)[0].strip()

        # Извлекаем docstring непосредственно перед теоремой (если есть)
        pre_text = text[max(0, start_pos - 1200):start_pos]
        doc_match = re.search(r'/--([\s\S]*?)-/\s*$', pre_text)
        docstring = doc_match.group(1).strip() if doc_match else ""

        # Разделяем формулировку (statement) и доказательство (proof) по `:= by`
        split_by = re.split(r':=\s*by\b', chunk, maxsplit=1)
        if len(split_by) == 2:
            statement = split_by[0].strip() + " := by"
            proof = split_by[1].strip()
        else:
            # Терм-доказательство без `by`
            split_term = chunk.split(":=", maxsplit=1)
            statement = split_term[0].strip() + " :="
            proof = split_term[1].strip() if len(split_term) == 2 else ""

        full_name = f"{namespace}.{name}" if namespace else name
        is_witness = "witness" in name.lower()

        records.append({
            "id": full_name,
            "name": name,
            "namespace": namespace,
            "kind": kind,
            "layer": layer,
            "file": rel_path,
            "is_anti_vacuity_witness": is_witness,
            "docstring": docstring,
            "imports": imports,
            "formal_statement": statement,
            "ground_truth_proof": proof,
            "proof_lines": len(proof.splitlines()),
        })
    return records

def build_benchmark():
    all_records = []
    for path in sorted(ROOT_DIR.rglob("*.lean")):
        if path.name == "AuditAll.lean":
            continue
        all_records.extend(extract_declarations_from_file(path))

    # Собираем словарь всех имён теорем проекта для построения графа зависимостей
    known_names = {r["name"]: r["id"] for r in all_records}
    edges = []

    for r in all_records:
        deps = set()
        # Ищем упоминания других теорем проекта внутри доказательства
        tokens = set(re.findall(r'\b[A-Za-z0-9_\']+\b', r["ground_truth_proof"]))
        for tok in tokens:
            if tok in known_names and known_names[tok] != r["id"]:
                deps.add(known_names[tok])
        r["local_dependencies"] = sorted(deps)
        for dep_id in r["local_dependencies"]:
            edges.append({"source": dep_id, "target": r["id"]})

    # 1. Сохраняем основной ML-датасет в формате JSONL (стандарт HuggingFace / LeanDojo)
    jsonl_path = OUT_DIR / "navier_stokes_lean4_benchmark.jsonl"
    with open(jsonl_path, "w", encoding="utf-8") as f:
        for r in all_records:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")

    # 2. Сохраняем граф зависимостей и статистику в JSON
    graph_data = {
        "benchmark_name": "NavierStokesMathlib-Lean4-PDE-Benchmark",
        "version": "1.0.1",
        "doi": "10.5281/zenodo.25236700",
        "lean_toolchain": "v4.32.0-rc1",
        "total_theorems_and_lemmas": len(all_records),
        "total_dependency_edges": len(edges),
        "witness_count": sum(1 for r in all_records if r["is_anti_vacuity_witness"]),
        "nodes": [
            {
                "id": r["id"],
                "layer": r["layer"],
                "kind": r["kind"],
                "is_witness": r["is_anti_vacuity_witness"],
                "in_degree": len(r["local_dependencies"]),
                "proof_lines": r["proof_lines"],
            }
            for r in all_records
        ],
        "edges": edges,
    }
    graph_path = OUT_DIR / "dependency_graph.json"
    graph_path.write_text(json.dumps(graph_data, indent=2, ensure_ascii=False), encoding="utf-8")

    print("=" * 72)
    print("ML-БЕНЧМАРК LEAN 4 УСПЕШНО СГЕНЕРИРОВАН")
    print("=" * 72)
    print(f"Всего теорем и лемм       : {len(all_records)}")
    print(f"Антивакуумных свидетелей  : {graph_data['witness_count']}")
    print(f"Рёбер зависимостей        : {len(edges)}")
    print(f"JSONL датасет (HF format) : {jsonl_path}")
    print(f"Граф зависимостей         : {graph_path}")
    print("=" * 72)

if __name__ == "__main__":
    build_benchmark()
