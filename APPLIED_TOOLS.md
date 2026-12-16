# Прикладная экосистема `NavierStokesMathlib`: от теорем Lean 4 к инженерным и научным инструментам

Математические теоремы, машинно верифицированные в интерактивном доказателе **Lean 4** (`NavierStokesMathlib`: 100 модулей, 444 теорем и лемм, 0 заглушек `sorryAx`, архивный DOI: [10.5281/zenodo.25289431](https://zenodo.org/records/25289431)), преобразованы в набор из **10 самодостаточных прикладных инструментов** на Python, PyTorch/JAX и C99. Каждый модуль опирается непосредственно на формально доказанные априорные оценки устойчивости и сохраняет их гарантии в прикладных задачах.

---

### 1. Инженерный CFD-стабилизатор подсеточной вязкости (`cfd_stabilizer/`)
* **Файлы:** `cfd_stabilizer/conformal_les_stabilizer.py` (`ConformalLESStabilizer`), бенчмарк `cfd_stabilizer/fast_crash_test.py`.
* **Математическая опора в Lean 4:** `SymmetricStrainDissipation.lean` (коэрцитивность симметричного тензора $\boldsymbol{\Pi} = 2\nu\varphi^2\mathbf{S}$), `SubcriticalW14Coercivity.lean` (безусловная регулярность в $W^{1,4}$ при $\kappa > 0$) и `VanishingPlanckLimit.lean` (минимальная инвазивность в ламинарной зоне).
* **Решаемая задача:** При моделировании высокорейнольдсовых турбулентных потоков на грубых сетках классические решатели уходят в численный взрыв (`NaN`), тогда как стандартная модель Смагоринского вызывает избыточную диссипацию и «замазывает» вихри.
* **Результат:** Стабилизатор автоматически усиливает вязкость по закону $\varphi^2(|\boldsymbol{\omega}|) = 1 + \kappa|\boldsymbol{\omega}|^2\ln(1 + |\boldsymbol{\omega}|^2/\omega_0^2)$ строго в зонах экстремального сдвига и вычисляет безопасный шаг времени (`adaptive_cfl_dt`), удерживая расчёт гладким при сохранении кинетической энергии вихря.

---

### 2. Физически-информированный нейросетевой регуляризатор (`sciml_pinn/`)
* **Файл:** `sciml_pinn/conformal_pinn_loss.py` (`ConformalNavierStokesPINNLoss`).
* **Математическая опора в Lean 4:** `CubeEnergyBalanceFromPDE.lean` и `BKMRegularityBridge.lean` (контроль дивергенции и критерий Била — Като — Майды).
* **Решаемая задача:** Обучение нейросетевых солверов гидродинамики — **Physics-Informed Neural Networks (PINN)** и **Fourier Neural Operators (FNO)** — часто страдает от градиентного взрыва и накопления высокочастотных артефактов при экстраполяции во времени.
* **Результат:** Дифференцируемая функция потерь (с поддержкой `torch.autograd` и автономным NumPy-бэкендом), встраивающая полный конформный вязкий тензор $\boldsymbol{\Pi}_{ij}$, штраф за нарушение несжимаемости ($\nabla \cdot \mathbf{u} = 0$) и контроль энстрофии непосредственно в цикл обратного распространения ошибки.

---

### 3. Байесовский конвейер поиска гравитационно-волновых эхо (`gw_echo_bayes/`)
* **Файл:** `gw_echo_bayes/echo_pipeline.py` (`RiceEchoBayesianAnalyzer`).
* **Математическая опора в Lean 4:** `GravitationalWaveEchoUnitarity.lean` (унитарность рассеяния $|R(k)|^2 + |T(k)|^2 = 1$ и вязкое подавление Фабри — Перо) и `WaldEntropyViscosity.lean`.
* **Решаемая задача:** Стандартизированная статистическая проверка моделей квантовых горизонтов, кротовых нор и файрволов на открытых данных гравитационно-волновых интерферометров LIGO / Virgo / KAGRA и обсерваторий третьего поколения (Einstein Telescope).
* **Результат:** Универсальный API, принимающий произвольный закон отражения $R(f, M_f, \chi_f, \theta)$ и вычисляющий ансамблевое правдоподобие на **точном распределении Райса** (`scipy.stats.rice`), байесовский фактор $\ln \mathcal{B}$ против бездиссипативных зеркал и классической ОТО, а также 95% CL границы параметров.

---

### 4. Генератор автономного C99-ядра с сертифицированным шагом $\Delta t$ (`cfl_codegen/`)
* **Файлы:** `cfl_codegen/verified_cfl_codegen.py` $\rightarrow$ генерирует `cfl_codegen/verified_conformal_step.c`.
* **Математическая опора в Lean 4:** `EpsteinZeta3D.lean` ($Z_3(2) < 16.54$) и `Cube3PoincareClosed.lean` (точная константа Пуанкаре $c_P = 1/L^2$).
* **Решаемая задача:** Разработка численных расчётных модулей для критических систем (авиация, энергетика, встроенные контроллеры), где запрещено динамическое выделение памяти и требуется априорная гарантия устойчивости шага интегрирования.
* **Результат:** По заданным параметрам области $(L, N, \nu, \kappa, E_0)$ генератор аналитически вычисляет гарантированный безопасный шаг $\Delta t_{\mathrm{certified}}$ и компилирует самодостаточный C99-исходник без внешних зависимостей.

---

### 5. Детектор предвестников вихревого коллапса в реальном времени (`singularity_monitor/`)
* **Файл:** `singularity_monitor/vorticity_monitor.py` (`VorticitySingularityMonitor`).
* **Математическая опора в Lean 4:** `VanishingPlanckLimit.lean` (оценка меры ядра по неравенству Чебышёва $\mu(\Omega_{\mathrm{core}}) \le 2E\kappa$) и `BKMRegularityBridge.lean`.
* **Решаемая задача:** Оперативный мониторинг потоковых данных (лидарный контроль сдвига ветра, PIV-диагностика в аэродинамических трубах, кавитационный контроль турбин) для раннего обнаружения перехода течения в лавинообразный турбулентный каскад.
* **Результат:** Потоковый анализатор, отслеживающий долю объёма критического ядра завихрённости, скорость роста энстрофии $dE/dt$, накопленный интеграл Била — Като — Майды и выдающий классификацию режима (`LAMINAR_STABLE`, `ELEVATED`, `CRITICAL_CASCADE`).

---

### 6. Спектральный GNN-регуляризатор на спиновых сетях $SU(2)$ (`spin_network_gnn/`)
* **Файл:** `spin_network_gnn/su2_graph_laplacian.py` (`SpinNetworkGraphLaplacian`).
* **Математическая опора в Lean 4:** `SpinNetworkSU2Laplacian.lean` (`su2_tetrahedral_laplacian_uv_cutoff`) и `DiscreteQuantumLaplacian.lean`.
* **Решаемая задача:** Подавление спектрального взрыва и пересглаживания признаков (*oversmoothing*) при обучении графовых нейронных сетей (GNN) на неструктурированных физических сетках.
* **Результат:** Квантово-регуляризованный дискретный лапласиан $\Delta_{SU(2)} = \Delta^{-1}(D - W)$ со строгой УФ-обрезкой энергии Дирихле $\mathcal{E}_D(f) \le (2d_{\max}/\Delta)\|f\|_{L^2}^2$ и гарантированным устойчивым шагом диффузии признаков.

---

### 7. Космологический симулятор отскока LQC и ПГВ (`lqc_cosmo_forecast/`)
* **Файл:** `lqc_cosmo_forecast/lqc_forecaster.py` (`LQCBounceForecastTool`).
* **Математическая опора в Lean 4:** `LQCHolonomyBounce.lean`, `BogoliubovParticleCreation.lean` и `ParameterFreePredictions.lean`.
* **Решаемая задача:** Беспараметрический расчёт наблюдаемых отпечатков петлевого квантового отскока (LQC) в спектре первичных гравитационных волн для космических и пульсарных обсерваторий (**LISA**, **NANOGrav / PTA**).
* **Результат:** Калькулятор критической плотности отскока $\rho_{\mathrm{crit}}^{\mathrm{LQC}}$, энтропии запутанности Паркера $S_{\mathrm{vN}} > 0$ и резонансного излома спектра при $k_{\mathrm{break}} / k_{\mathrm{bounce}} = 0.0170$.

---

### 8. ML-бенчмарк для систем автоматического доказательства теорем (`benchmark/`)
* **Файлы:** `benchmark/navier_stokes_lean4_benchmark.jsonl` и `benchmark/dependency_graph.json`, опубликованные на **Hugging Face Datasets** ([RrTon/NavierStokesMathlib-Lean4-PDE-Benchmark](https://huggingface.co/datasets/RrTon/NavierStokesMathlib-Lean4-PDE-Benchmark)).
* **Решаемая задача:** Оценка и дообучение больших языковых моделей (LLM Theorem Provers) на сложных многофайловых задачах нелинейных УЧП и математической физики, выходящих за пределы олимпиадных задач.
* **Результат:** Структурированный граф из **444 верифицированных теорем и лемм**, **74 антивакуумных свидетеля** (`witness_*`) и **500 направленных рёбер зависимостей (DAG)** без единой заглушки `sorryAx`.

---

### 9. Аудитор ML-моделей турбулентности (`uv_closure_benchmark/`)
* **Файл:** `uv_closure_benchmark/uv_auditor.py` (`UVClosureAuditor`).
* **Математическая опора в Lean 4:** `UVUniversalityTheorem.lean` (`AdmissibleUVCompletion`) и `SymmetricStrainDissipation.lean`.
* **Решаемая задача:** Автоматический формальный «техосмотр» пользовательских и нейросетевых моделей подсеточной вязкости (ML-LES) перед запуском в промышленных CFD-пакетах.
* **Результат:** Проверяет инфракрасный предел соответствия $\varphi^2(0) = 1$, неотрицательную коэрцитивность $\varphi^2 \ge 1$ и УФ-запас прочности относительно 1-петлевого логарифмического порога, отсеивая модели с насыщением или отрицательной диффузией.

---

### 10. Геометрический регуляризатор Flow Matching / CNF (`wasserstein_flow_reg/`)
* **Файл:** `wasserstein_flow_reg/flow_regularizer.py` (`WassersteinFlowRegularizer`).
* **Математическая опора в Lean 4:** `SubcriticalW14Coercivity.lean` ($W^{1,4}$-коэрцитивность).
* **Решаемая задача:** Подавление пересечения траекторий и взрыва якобиана при обучении генеративных моделей на базе ОДУ (Flow Matching, Continuous Normalizing Flows).
* **Результат:** Неинвазивный штраф $(\varphi^2 - 1)\|\mathbf{S}\|_F^2$, который сохраняет $\varphi^2 \approx 1$ в гладких областях латентного пространства (`0.0%` вмешательства) и жёстко выпрямляет траектории в зонах резкого сдвига.

---

## Минимальные рабочие примеры (MWE) для быстрого старта

Все 10 прикладных модулей работают автономно на стандартном Python (`numpy`, `scipy`, опционально `torch` и `datasets`) без необходимости устанавливать Lean 4. Запускать команды нужно из корневой директории репозитория.

### 1. `cfd_stabilizer/` — Стабилизатор грубых сеток CFD (`ConformalLESStabilizer`)
```bash
python -c "import numpy as np; from cfd_stabilizer.conformal_les_stabilizer import ConformalLESStabilizer; s = ConformalLESStabilizer(nu=1e-4, kappa=1e-3, omega_0=1.0); w = np.full((16,16,16,3), 25.0); p2 = float(s.compute_conformal_factor(w).max()); print('max(phi^2):', round(p2, 4), '| dt_cfl:', round(float(s.adaptive_cfl_dt(0.1, 10.0, p2)), 6))"
```
**Ожидаемый вывод:**
```text
max(phi^2): 1.0815 | dt_cfl: 0.0035
```

### 2. `sciml_pinn/` — Физически-информированная функция потерь (`ConformalNavierStokesPINNLoss`)
```bash
python sciml_pinn/conformal_pinn_loss.py
```
**Ожидаемый вывод:**
```text
NumPy-верификация PINN Loss (бездивергентный батч B=128):
Total Loss = 0.003897 | PDE Residual = 0.000003 | Div Loss = 0.00e+00 | max(phi^2) = 5.0627
```

### 3. `gw_echo_bayes/` — Байесовский анализатор гравитационно-волновых эхо (`RiceEchoBayesianAnalyzer`)
```bash
python gw_echo_bayes/echo_pipeline.py
```
**Ожидаемый вывод:**
```text
ln B (Model alpha=1 vs Mirror alpha=0) : +15.37
ln B (Model alpha=1 vs GR R0=0)        : -0.39
Нижний предел при R0=1 (95% CL)        : alpha >= 1.061
```

### 4. `cfl_codegen/` — Генератор автономного C99-ядра (`VerifiedCFLCodegen`)
```bash
python cfl_codegen/verified_cfl_codegen.py
```
**Ожидаемый вывод:**
```text
Верхняя оценка барьера phi^2_max : 1223.5483
Сертифицированный шаг времени dt : 9.504777e-03 с
Сгенерирован C99-файл            : cfl_codegen/verified_conformal_step.c
```

### 5. `singularity_monitor/` — Потоковый детектор предвестников коллапса (`VorticitySingularityMonitor`)
```bash
python singularity_monitor/vorticity_monitor.py
```
**Ожидаемый вывод:**
```text
Кадр 1 | Статус: LAMINAR_STABLE   | max|w|= 11.35 | dE/dt=     0.0 | Ядро=0.00% (граница=1.95%)
Кадр 2 | Статус: CRITICAL_CASCADE | max|w|= 19.58 | dE/dt=  8696.2 | Ядро=1.56% (граница=3.71%)
Кадр 3 | Статус: CRITICAL_CASCADE | max|w|= 39.78 | dE/dt= 41712.6 | Ядро=1.56% (граница=12.11%)
Кадр 4 | Статус: CRITICAL_CASCADE | max|w|= 84.86 | dE/dt=202314.7 | Ядро=1.56% (граница=52.90%)
```

### 6. `spin_network_gnn/` — Спектральный лапласиан на спиновых сетях SU(2) (`SpinNetworkGraphLaplacian`)
```bash
python spin_network_gnn/su2_graph_laplacian.py
```
**Ожидаемый вывод:**
```text
Квант площади SU(2) (Delta)         : 5.170046
Макс. собственное значение lambda_max: 1.207631 (УФ-потолок = 1.547375)
Энергия Дирихле E_D(f)               : 376.421002 <= 736.770767
Выполнение формальной границы Lean 4 : True
```

### 7. `lqc_cosmo_forecast/` — Космологический симулятор отскока LQC (`LQCBounceForecastTool`)
```bash
python lqc_cosmo_forecast/lqc_forecaster.py
```
**Ожидаемый вывод:**
```text
Критическая плотность отскока rho_crit : 0.409203 rho_P
Масштаб отскока k_bounce               : 3.206931 l_P^-1
Резонансный излом k_break              : 0.054518 l_P^-1 (k/k_b = 0.0170)
Подавление мощности P_T^conf / P_T^LQC : 0.4669 (-53.3%)
Положительный наклон в окне LISA/PTA   : dn_T = +0.0054
Энтропия Паркера (при |beta|^2=0.082)  : S_vN = 0.290359 k_B > 0
```

### 8. `uv_closure_benchmark/` — Формальный аудитор ML-LES моделей (`UVClosureAuditor`)
```bash
python uv_closure_benchmark/uv_auditor.py
```
**Ожидаемый вывод:**
```text
1. Conformal Planckian Log (Наша модель)     | PASS (CERTIFIED STABLE)   | IR=1.000 | min(phi^2)=    1.00 | UV-запас=1.00e+00x
2. Ladyzhenskaya-Smagorinsky (Степенная)     | PASS (CERTIFIED STABLE)   | IR=1.000 | min(phi^2)=    1.00 | UV-запас=1.50e+00x
3. Недообученная ML-LES (Насыщение tanh)     | FAIL (UV DEFICIT)         | IR=1.000 | min(phi^2)=    1.00 | UV-запас=1.90e-06x
4. Дестабилизирующая ML-LES (Отриц. диффузия) | FAIL (NEGATIVE DIFFUSION) | IR=1.000 | min(phi^2)=-19499.00 | UV-запас=-1.15e-02x
```

### 9. `wasserstein_flow_reg/` — W^{1,4}-регуляризатор для Flow Matching (`WassersteinFlowRegularizer`)
```bash
python wasserstein_flow_reg/flow_regularizer.py
```
**Ожидаемый вывод:**
```text
1. Гладкий 16D поток            : Loss=0.000226 | mean(phi^2)=1.0162 | активных=0.0%
2. Схлопывание траекторий (16D) : Loss=0.664793 | max(phi^2) =4.67 | активных=12.5%
```

### 10. `benchmark/` — ML-датасет формальных доказательств на Hugging Face
```bash
python -c "import json; rows = [json.loads(l) for l in open('benchmark/navier_stokes_lean4_benchmark.jsonl', encoding='utf-8')]; print('Theorems:', len(rows), '| Witnesses:', sum(r['is_anti_vacuity_witness'] for r in rows))"
```
**Ожидаемый вывод:**
```text
Theorems: 444 | Witnesses: 74
```
