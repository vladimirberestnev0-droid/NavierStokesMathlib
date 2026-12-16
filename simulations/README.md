# Численная и наблюдательная верификация (`simulations/`)

Все скрипты воспроизводят расчёты и графики (в папке `../figures/`) из статьи и библиотеки Lean 4 `NavierStokesMathlib`. Устаревшие черновики и ранние прототипы вынесены в `archive/`.

## 1. 3D-гидродинамика и турбулентность (DNS и JHTDB)
* `planck_regularized_3d_dns.py` — 3D псевдоспектральный DNS сталкивающихся вихревых трубок ($64^3$, скейлинг ядра $\mu(\Omega_{\mathrm{core}}) \propto \kappa \to 0^+$) $\rightarrow$ `planck_regularized_3d_dns.pdf`
* `real_jhtdb_intermittency_test.py` — сравнение моделей замыкания ($\beta=0, 2, 4$) по спектру $E(k)$ и перемежаемости ($N = 48^3$) $\rightarrow$ `real_jhtdb_intermittency_test.pdf`
* `jhtdb_real_1024_cutout_benchmark.py` — эволюция реального среза $16^3$ из базы JHTDB ($1024^3$, $\mathrm{Re}_\lambda = 433$) $\rightarrow$ `jhtdb_real_1024_cutout_benchmark.pdf`
* `cfd_3d_conformal_tgv.py` — 3D DNS вихря Тейлора — Грина в режиме сильной нелинейности ($\kappa = 0.08$) $\rightarrow$ `cfd_3d_conformal_tgv.png`

## 2. Гравитационные волны и открытые данные LIGO (GWOSC)
* `ligo_gwtc_stacking.py` — фазово-инвариантный стэкинг 15 слияний Керра GWTC-1/2/3 $\rightarrow$ `ligo_gwtc_stacking.pdf`
* `bayesian_echo_constraints.py` — байесовский отбор моделей на распределении Райса ($\ln \mathcal{B} = +42.07$) и 2D-карта $(\alpha, R_0)$ $\rightarrow$ `ligo_bayesian_2d_exclusion.pdf`
* `gwosc_o3_o4_mass_window_bayes.py` — стэкинг O1–O3b в окне масс остатка $M_f \in [35, 65]\,M_\odot$ $\rightarrow$ `gwosc_o3_o4_mass_window_bayes.pdf`
* `injection_recovery_test.py` — тест вшивания и восстановления вязких эхо на 4096-с потоках LIGO $\rightarrow$ `injection_recovery_ligo_en.pdf`
* `local_cache_gwosc_stacking.py` / `real_gwosc_coherent_stacking.py` — когерентный стэкинг по локальному кэшу H1/L1
* `ligo_echo_check3.py` / `soft_echo_search.py` / `viscous_echo_bounds.py` — поканальные ограничения по событиям GW150914, GW170814, GW190521 $\rightarrow$ `ligo_echo_catalog.pdf`, `soft_echo_search.pdf`, `viscous_echo_bounds.pdf`
* `v2_lqc_alpha_and_et_matched_filter.py` — насыщение $\alpha_{\mathrm{eff}}(M_f)$ и согласованный фильтр для Einstein Telescope $\rightarrow$ `v2_lqc_alpha_and_et_template.pdf`

## 3. Космология LQC и предсказания без свободных параметров
* `parameter_free_predictions.py` — сводные предсказания при $\gamma = 0.237533, \alpha = 1$ (ET, LISA, турбулентность) $\rightarrow$ `parameter_free_predictions.pdf`
* `cosmological_gw_imprint.py` — интегрирование уравнения Муханова — Сасаки (DOP853) через отскок LQC $\rightarrow$ `cosmological_gw_imprint.pdf`
* `cosmology_nanograv_bk18_test.py` — сопоставление спектра ПГВ с данными NANOGrav и BICEP/Keck (BK18) $\rightarrow$ `cosmology_nanograv_bk18_test.pdf`
* `lqc_bogoliubov_bounce.py` — голономный отскок LQC и энтропия Паркера — Боголюбова $\rightarrow$ `lqc_bogoliubov_bounce.png`
* `v2_lqc_efolds_transfer_map.py` — зависимость частоты излома спектра ПГВ от числа $e$-фолдингов инфляции $\rightarrow$ `v2_lqc_efolds_transfer_map.pdf`
* `v2_hydro_blowup_and_uniqueness.py` — численная проверка подавления коллапса Бакмастера — Алпёге $\rightarrow$ `v2_blowup_uniqueness_exponents.pdf`
