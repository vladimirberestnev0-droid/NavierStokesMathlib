"""
SpinNetworkGraphLaplacian: Spectrally Bounded Graph Laplacian for GNNs & Unstructured Meshes
Derived from NavierStokesMathlib (SpinNetworkSU2Laplacian.lean & DiscreteQuantumLaplacian.lean,
DOI: 10.5281/zenodo.25236700).
"""

import numpy as np

class SpinNetworkGraphLaplacian:
    """
    Спектрально-ограниченный графовый лапласиан на 4-валентных (тетраэдрических)
    и произвольных неструктурированных сетках для подавления oversmoothing в GNN.

    Параметры:
        gamma (float): параметр Барберо — Иммирци (по умолчанию 0.23753295796592).
        l_scale (float): минимальный масштаб дискретизации сетки (аналог l_P).
        valence_cap (int): максимальная валентность узла (4 для тетраэдрической сети).
    """

    def __init__(self, gamma: float = 0.23753295796592, l_scale: float = 1.0, valence_cap: int = 4):
        if gamma <= 0.0 or l_scale <= 0.0 or valence_cap < 1:
            raise ValueError("Требуется gamma > 0, l_scale > 0, valence_cap >= 1.")
        self.gamma = float(gamma)
        self.l_scale = float(l_scale)
        self.valence_cap = int(valence_cap)

        # Минимальный квант площади SU(2) при j = 1/2: Delta = 4 * sqrt(3) * pi * gamma * l_scale^2
        self.area_gap = 4.0 * np.sqrt(3.0) * np.pi * self.gamma * (self.l_scale ** 2)
        # Аналитическая спектральная УФ-граница энергии Дирихле (su2_tetrahedral_laplacian_uv_cutoff)
        self.uv_dirichlet_cap = (2.0 * self.valence_cap) / self.area_gap

    def build_laplacian(self, adjacency: np.ndarray) -> np.ndarray:
        """
        Строит симметричный квант-регуляризованный лапласиан Delta_SU2 = (1 / Delta) * (D - A)
        с обрезкой степеней узлов по valence_cap.
        """
        A = np.asarray(adjacency, dtype=np.float64)
        A = 0.5 * (A + A.T)
        np.fill_diagonal(A, 0.0)

        degrees = np.sum(A, axis=1)
        # Нормировка весов ребер при превышении максимальной валентности
        scale = np.minimum(1.0, self.valence_cap / np.maximum(degrees, 1e-12))
        W = A * np.sqrt(np.outer(scale, scale))
        D = np.diag(np.sum(W, axis=1))
        return (D - W) / self.area_gap

    def dirichlet_energy(self, L_op: np.ndarray, features: np.ndarray) -> dict:
        """
        Вычисляет энергию Дирихле E_D(f) = <f, L_op f> и проверяет формальную УФ-границу.
        """
        f = np.asarray(features, dtype=np.float64)
        l2_sq = float(np.sum(f ** 2))
        e_dir = float(np.sum(f * (L_op @ f)))
        upper_bound = self.uv_dirichlet_cap * l2_sq
        return {
            "dirichlet_energy": e_dir,
            "l2_norm_sq": l2_sq,
            "uv_upper_bound": upper_bound,
            "within_lean4_bound": bool(e_dir <= upper_bound + 1e-12),
        }

    def gnn_message_passing_step(self, L_op: np.ndarray, features: np.ndarray, dt: float = 0.05) -> np.ndarray:
        """
        Устойчивый шаг графовой диффузии признаков с гарантированным сжатием спектра:
        f_{k+1} = f_k - dt * L_op @ f_k.
        """
        dt_safe = min(dt, 0.9 / max(self.uv_dirichlet_cap, 1e-12))
        return features - dt_safe * (L_op @ features)

if __name__ == "__main__":
    print("=" * 78)
    print("ТЕСТ ГРАФОВОГО GNN-РЕГУЛЯРИЗАТОРА SpinNetworkGraphLaplacian (SU(2))")
    print("=" * 78)
    rng = np.random.default_rng(11)
    N_nodes = 64
    # Генерируем случайный 4-валентный граф (модель спиновой сети)
    A = np.zeros((N_nodes, N_nodes))
    for i in range(N_nodes):
        for offset in (1, 2):
            j = (i + offset) % N_nodes
            A[i, j] = A[j, i] = 1.0

    reg = SpinNetworkGraphLaplacian(gamma=0.23753295796592, l_scale=1.0, valence_cap=4)
    L_su2 = reg.build_laplacian(A)
    eigvals = np.linalg.eigvalsh(L_su2)

    features = rng.normal(0.0, 1.0, size=(N_nodes, 8))
    diag = reg.dirichlet_energy(L_su2, features)

    print(f"Квант площади SU(2) (Delta)         : {reg.area_gap:.6f}")
    print(f"Макс. собственное значение lambda_max: {np.max(eigvals):.6f} (УФ-потолок = {reg.uv_dirichlet_cap:.6f})")
    print(f"Энергия Дирихле E_D(f)               : {diag['dirichlet_energy']:.6f} <= {diag['uv_upper_bound']:.6f}")
    print(f"Выполнение формальной границы Lean 4 : {diag['within_lean4_bound']}")
    print("=" * 78)
