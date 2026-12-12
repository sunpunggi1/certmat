# CertMat: Certified Robust Phase and Elastic Stability Verifier

[![ChemRxiv](https://img.shields.io/badge/ChemRxiv-10.26434%2Fchemrxiv.15012737%2Fv1-B91C1C.svg)](https://doi.org/10.26434/chemrxiv.15012737/v2)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.16.0_(0_sorry)-059669.svg)](lean/)
[![Theorems](https://img.shields.io/badge/Mechanized_Theorems-53%2F53_Standard_Axioms-2563EB.svg)](results/lean_verification_report.json)
[![Certificates](https://img.shields.io/badge/Lean_Verified_TSVs-95%2C348%2F95%2C348-7C3AED.svg)](results/)
[![Tests](https://img.shields.io/badge/Pytest-15%2F15_Passed-16A34A.svg)](tests/test_certmat.py)
[![License: MIT](https://img.shields.io/badge/License-MIT-F59E0B.svg)](LICENSE)

**CertMat** is an exact rational ($\mathbb{Q}$) certificate generator and machine-checked **Lean 4** formal verification kernel (`leanprover/lean4:v4.16.0`, zero Mathlib dependencies, zero `sorry` or non-standard axioms across **53 designated core theorems**) for auditing worst-case **thermodynamic phase stability** (convex hull) and **mechanical Born elastic stability** ($C \succ 0$) under DFT and MLIP prediction uncertainties.

Across **1,312,869 stability evaluations** ($\le$ **927,417** distinct material IDs across four public materials databases: **Google DeepMind GNoME** PBE + r2SCAN, **NIST JARVIS-DFT 3D** phase + 6x6 elastic, and **Matbench Discovery WBM**)—CertMat decouples untrusted floating-point search from a self-contained Lean 4 Trusted Computing Base (TCB) and cross-verifies **95,348 / 95,348** serialized rational certificates (including two-sided `INTERVAL_FRAGILE` flip witnesses) with zero failures.

![CertMat Verification Architecture](paper/figures/fig5_certmat_architecture.png)

---

## Headline Empirical Findings

| Benchmark Database | Scope Audited | Key Certified Findings |
| :--- | ---: | :--- |
| **GNoME Matched PBE vs. r2SCAN** | 117,043 x 2 | **Theorem 2 validated**: correlated elemental shifts explain $R^2 = 73.51\%$ of discrepancy variance (MAE $78.90 \to 30.96$ meV/atom). Exact-LP Fragile flags separate real r2SCAN flips with **24.65x relative risk** (`0.46%` vs. `11.36%`, ROC-AUC `0.8948` vs. uniform LP `0.8969`; external `Decomp Energy` proxy **5.10x** RR, `96.40%` recall). |
| **GNoME PBE / r2SCAN Full** | 554,054 / 139,541 | **12,461 (2.99%)** PBE and **4,552 (3.45%)** r2SCAN nominally stable phases exhibit heterogeneous **Phase Switching** (59 / 27 critical Robust-to-Fragile reversals, up to `34.48%` / `50.52%` scale overestimation). |
| **NIST JARVIS-DFT 3D Phase** | 93,902 | **76.06%** of 25,908 ground states are fragile under heterogeneous intervals (`69.76%` at 25 meV; `75.36%` under $\sigma_{\text{elem}}=0$ ablation). **Upstream Data Integrity Discovery:** `63,386` entries in `jdft_3d-9-24-2025.json` have `ehull > 1.0 eV/atom` consistent with dividing per-atom `optb88vdw_total_energy` a second time by $N_{\text{fu}}$ (median residual `0.00677 eV` vs. `2.605` / `2.108 eV` negative controls). |
| **NIST JARVIS-DFT 3D Elastic** | 34,323 tensors | **11,481 (33.45%)** fail exact Born stability with Lean-verified rational strain counterexamples. Among 22,842 Born-PD crystals, **1,517 (6.64%)** are fragile under 5 GPa SO(3)-invariant Mandel perturbations (`2,643 / 11.57%` Voigt), with bidirectional Lean certificates (`MANDEL_WEYL_ROBUST` + `MANDEL_WEYL_FRAGILE`). **8.17%** (`2,805`: `2,797` pure crystal-system + `8` asymmetry-only) exceed 1 GPa even allowing VASP axis permutations. |
| **Matbench Discovery WBM** | 256,963 | **19,894 of 42,688 (46.60%)** static-MP2020-stable candidates become strictly unstable on the full augmented WBM hull (`44.68%` pure WBM competitors only; `40.80%` prototype subset on full hull; **`33.27%`** on symmetrically rebuilt 215,488-prototype hull). |

<p align="center">
  <img src="paper/figures/fig1_gnome_theorem2_and_crossval.png" width="49%" alt="GNoME Theorem 2 and Cross-Validation" />
  <img src="paper/figures/fig2_jarvis_ehull_forensic.png" width="49%" alt="JARVIS ehull Forensic Audit" />
</p>
<p align="center">
  <img src="paper/figures/fig3_jarvis_elastic_born_mandel.png" width="49%" alt="JARVIS Elastic Born and Mandel Audit" />
  <img src="paper/figures/fig4_wbm_collapse_and_phase_switching.png" width="49%" alt="WBM Collapse and Phase Switching" />
</p>

---

## Mechanized Lean 4 Kernel (53 Core Theorems, 0 `sorry`)

1. **Theorem 1 — Farkas Primal-Dual Soundness (`lean/CertMat/Farkas.lean`):** Non-negative decompositions $\lambda$ with $\sum_i \lambda_i E_i < E_x$ certify unconditional instability (`farkas_primal_unstable_excludes_dual`); chemical potentials $\mu$ with $\mu \cdot c_i \le E_i$, $E_x + \delta \le \mu \cdot c_x$, and enforced $\delta \ge 0$ certify universal stability (`checkDualStable_on_hull_sound`).
2. **Theorem 2 — Elemental Reference-Shift Cancellation (`lean/CertMat/RefErrorCancel.lean`):** Composition-linear elemental shifts $\sum_e c_{ie}\delta\mu_e$ cancel identically along every composition-conserving decomposition (`ref_error_exact_cancellation`); only non-linear residual differences $\eta_i$ can flip phase stability (`only_residual_error_flips_stability`).
3. **Theorem 3 — Heterogeneous Interval Robustness & Phase Switching (`lean/CertMat/IntervalHull.lean`):** Worst-case corner certificates at $(U_x, L)$ and $(L_x, U)$ hold universally across the entire continuous uncertainty box (`interval_robust_stable_universal`, `interval_robust_unstable_universal`), paired with an exact Charnes-Cooper solver for $\varepsilon^*(x)$ and constructive `INTERVAL_FRAGILE_*` witnesses.
4. **Theorem 4 — Born $LDL^T$ & Bidirectional Voigt / SO(3)-Invariant Mandel Weyl Bounds (`lean/CertMat/BornElastic.lean`):** Exact rational $LDL^T$ positive-definiteness (`born_pd_of_ldlt`), constructive strain counterexamples (`not_born_pd_of_witness`), and bidirectional pure-rational (no irrational $\sqrt{2}$) SO(3)-invariant Mandel/Kelvin Frobenius-Weyl robustness and constructive rank-1 fragility theorems (`weighted_shifted_ldlt_frob_robust_born`, `weighted_weyl_fragile_of_witness`).

---

## Quickstart & One-Click Verification

```powershell
# 1. Verify all 4 datasets (SHA-256), Lean 4 build & 53 axioms,
#    95,348 TSV certificates, 540 raw-DB binding checks, 15 pytest suites, and Git-tracked release manifest:
.venv\Scripts\python.exe reproduce_all.py --verify-only

# 2. Run unit, fuzzer, differential Lean-Python parity, and paper-consistency tests:
.venv\Scripts\python.exe -m pytest -v

# 3. Reproduce the JARVIS-DFT 3D published ehull double-division finding directly from raw JSON:
.venv\Scripts\python.exe scripts/repro_jarvis_ehull_bug.py

# 4. Regenerate all 5 publication figures (PNG 300 DPI + vector PDF):
.venv\Scripts\python.exe scripts/generate_figures.py

# 5. Full end-to-end recomputation from raw datasets (safe default: --workers 2):
.venv\Scripts\python.exe reproduce_all.py --full --workers 2
```

> **Note:** `reproduce_all.py --verify-only` checks the existing SHA-256-locked artifacts in `results/` against `lean/.lake/build/bin/certmat-check.exe` (approx. 85 seconds). Full recomputation across all 1.31M evaluations (`--full`) takes approx. 35-45 minutes with 12 workers or 1.5-2 hours with 2 workers.

---

## Repository Layout

```text
certmat/
├── lean/                      # Standalone Lean 4 v4.16.0 kernel (0 Mathlib, 0 sorry)
│   ├── CertMat/               # ExactRat, Farkas, RefErrorCancel, IntervalHull, BornElastic, Checker
│   └── Main.lean              # Compiled CLI checker (`certmat-check`) for 12 certificate types
├── certmat/                   # Exact rational (Fraction + HiGHS + Z3 SMT) Python verification engine
├── scripts/
│   ├── download_datasets.py   # Hard-pinned SHA-256 downloader for GNoME, JARVIS, and WBM
│   ├── run_full_audit.py      # Full 5-stage database audit and TSV certificate emitter
│   ├── run_supplementary_analysis.py # Elastic breakdown, zero-elem ablation, GroupKFold OOS CV
│   ├── generate_figures.py    # 300 DPI PNG + vector PDF figure generator
│   └── repro_jarvis_ehull_bug.py # Standalone JARVIS ehull double-division forensic script
├── paper/
│   ├── certmat_paper.md       # Full English manuscript with embedded figures & DOI references
│   ├── certmat_paper.tex      # Overleaf / arXiv / ChemRxiv-ready LaTeX manuscript
│   ├── references.bib         # Verified BibTeX bibliography (14 DOIs)
│   ├── certmat_summary_ko.md  # Korean executive summary report (한국어 요약 보고서)
│   ├── jarvis_issue_draft.md  # Ready-to-file GitHub issue draft for `usnistgov/jarvis`
│   └── figures/               # Publication-ready PNG (300 DPI) + vector PDF figures
├── results/                   # Summary JSONs, 95,348 TSV certificates, Lean & SHA-256 manifests
├── tests/test_certmat.py      # 15 comprehensive unit, differential, axiom & consistency tests
└── reproduce_all.py           # End-to-end fail-closed reproduction & verification orchestrator
```

---

## Version 3.0.0

- Clarifies the scope of 1,278,545 phase evaluations with competitors and the distinct set of 95,348 validated certificates (30,000 phase and 65,348 elastic).
- Clarifies that the 24.65 risk ratio compares Fragile and Robust groups; it is not an improvement over the uniform LP baseline (ROC AUC 0.8948 versus 0.8969).
- Fixes an undefined variable in the GNoME regeneration summary. Both replays of the 117,043 matched pairs retained the reported risk ratio and AUC. Archived data and certificates are unchanged.
- Documents JARVIS snapshot anomalies without claiming a confirmed upstream cause.

## Documentation & Issue Report
- **Previously posted ChemRxiv Preprint (Version 2):** [10.26434/chemrxiv.15012737/v2](https://doi.org/10.26434/chemrxiv.15012737/v2)
- **Full Paper (Markdown & LaTeX):** [paper/certmat_paper.md](paper/certmat_paper.md) | [paper/certmat_paper.tex](paper/certmat_paper.tex) | [paper/references.bib](paper/references.bib)
- **Korean Summary Report (한국어 요약):** [paper/certmat_summary_ko.md](paper/certmat_summary_ko.md)
- **NIST JARVIS Upstream Bug Report:** [usnistgov/jarvis#343](https://github.com/usnistgov/jarvis/issues/343) ([local draft](paper/jarvis_issue_draft.md))

## Citation

If you use **CertMat** in your research, please cite the ChemRxiv preprint:

```bibtex
@misc{choi2026certmatv3,
  title        = {CertMat: Formally Certified Robust Phase and Elastic Stability Verification Across Over One Million Inorganic Phase-Stability Evaluations},
  author       = {Choi, Hyungyu},
  year         = {2026},
  month        = dec,
  howpublished = {GitHub release v3.0.0 (earlier preprint: ChemRxiv Version 2)},
  url          = {https://github.com/sunpunggi1/certmat}
}
```

## License
Released under the [MIT License](LICENSE).
