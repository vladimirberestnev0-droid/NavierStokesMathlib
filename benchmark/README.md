---
license: mit
language:
- en
- ru
tags:
- lean4
- mathlib
- theorem-proving
- formal-verification
- navier-stokes
- partial-differential-equations
- mathematical-physics
- loop-quantum-cosmology
pretty_name: NavierStokesMathlib Lean 4 PDE & Mathematical Physics Benchmark
size_categories:
- n<1K
configs:
  - config_name: default
    data_files:
      - split: train
        path: navier_stokes_lean4_benchmark.jsonl
---

# NavierStokesMathlib-Lean4-PDE-Benchmark

**Machine-verified Lean 4 / Mathlib benchmark for nonlinear PDEs, constructive functional analysis, 4D Weyl conformal geometry, and Loop Quantum Cosmology (444 theorems & lemmas, 74 anti-vacuity witnesses, 500 dependency edges, zero `sorryAx`).**

* **Source Repository:** [https://github.com](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib)
* **Archival DOI (Zenodo):** [10.5281/zenodo.25289431](https://zenodo.org/records/25289431)
* **Lean Toolchain:** `v4.32.0-rc1` (Mathlib)

---

## Dataset Statistics

| Metric | Value |
| :--- | :---: |
| Total Theorems & Lemmas | 444 |
| **Anti-Vacuity Witnesses (`witness_*`)** | **74** |
| Directed Dependency Edges (DAG) | 500 |
| Formalized Lean 4 Modules | 100 |
| **Unproven Placeholders (`sorryAx`)** | **0** |

---

## Files in `benchmark/`

1. **`navier_stokes_lean4_benchmark.jsonl`** — JSON Lines dataset formatted for LLM theorem proving and premise selection (LeanDojo / Hugging Face compatible). Each line contains:
   * `id`: Fully qualified Lean 4 declaration identifier (`namespace.name`)
   * `layer`: Architectural layer (`Layer1_Foundations`, `Layer2_SpectralGalerkin`, `Layer3_ConformalRegularity`, `Layer4_RicciEinsteinPlanck`, `Master_GrandUnified`)
   * `kind`: `theorem` or `lemma`
   * `is_anti_vacuity_witness`: Boolean flag identifying constructive non-vacuity witnesses
   * `docstring`: Natural-language mathematical/physical specification
   * `imports`: Module import context
   * `formal_statement`: Input theorem header ending with `:= by`
   * `ground_truth_proof`: Verified Lean 4 tactic proof
   * `local_dependencies`: List of internal project theorems referenced in the proof
2. **`dependency_graph.json`** — Complete directed acyclic graph (`nodes` + `edges`) for curriculum learning, graph neural networks, and RAG-based premise retrieval.

---

## Quick Usage (Python)

```python
import json

with open("benchmark/navier_stokes_lean4_benchmark.jsonl", encoding="utf-8") as f:
    dataset = [json.loads(line) for line in f]

print(f"Loaded {len(dataset)} verified Lean 4 theorems.")
print("Sample theorem:", dataset[0]["id"], "| Layer:", dataset[0]["layer"])
```

---

## Citation

```bibtex
@software{berestnev_2026_navierstokesmathlib,
  author       = {Berestnev, Vladimir},
  title        = {{NavierStokesMathlib: Formal Verification in Lean 4 of Conformal-Planckian Regularization for 3D Navier-Stokes Equations, 4D Weyl Geometry, LQC Bounce, and Bayesian LIGO Constraints}},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {v2.0.0},
  doi          = {10.5281/zenodo.25236700},
  url          = {https://zenodo.org/records/25289431}
}
```
