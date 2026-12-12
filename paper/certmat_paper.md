# Auditing Phase and Elastic Stability with CertMat

*Exact certificates and their scope across 1,312,869 evaluations*

Version 3 | December 2026

## Abstract

CertMat uses exact rational witnesses to test how energy and stiffness uncertainties affect phase and elastic stability. Lean 4 checks the underlying theorems and the witnesses supplied to it. The audit covers 1,278,545 phase evaluations with competing phases, one entry without a competitor and 34,323 elastic tensors. The compiled checker accepted all 95,348 serialized certificates. These comprise 30,000 phase records sampled across six runs and 65,348 elastic records, with multiple records possible per tensor. Python handles catalog assembly and population statistics.

Across 117,043 matched GNoME entries, a composition-linear fit explained 73.51% of the variance in PBE-to-r2SCAN formation-energy differences. Of 116,877 entries stable on the matched PBE hull, 5,231 became unstable on the matched r2SCAN hull. The flip rate was 11.36% in the heterogeneous Fragile group and 0.46% in the Robust group (risk ratio 24.65, recall 93.50%). The continuous heterogeneous score had ROC AUC 0.8948 versus 0.8969 for the uniform LP margin. A separate external proxy gave a risk ratio of 5.10 and flagged 83.98% of eligible entries.

Of 34,323 symmetrized JARVIS tensors, 11,481 failed positive definiteness. At 5 GPa, 2,643 of the 22,842 positive-definite tensors were fragile in the Voigt metric and 1,517 in the Mandel metric. Among 42,688 WBM candidates stable against static MP2020, 19,894 were unstable on the augmented WBM hull. Rebuilding the hull on the prototype subset gave 10,913 of 32,805.

In the pinned JARVIS snapshot, 63,386 of 93,902 published `ehull` values exceeded 1 eV/atom. A second-division model had a median absolute residual of 0.00677 eV/atom on 92,955 multinary entries. This fit supports a scaling hypothesis. The upstream cause remains unverified.

---

## 1. Introduction

Automated materials discovery pipelines screen candidate crystals for phase stability on a specified compositional hull ($E_{\text{hull}}=0$) and mechanical Born stability of the symmetrized stiffness matrix ($C\succ0$). A point estimate alone does not specify which verdicts persist under perturbations.

1. **Variation across chemistries.** We evaluate PBE-to-r2SCAN disagreement and sensitivity to specified energy widths. We have no experimental synthesis labels.
2. **Neglected Decomposition Pathway Switching (*Phase Switching*).** Under heterogeneous phase uncertainties $E_i \in [E_i - \varepsilon w_i, E_i + \varepsilon w_i]$, checking only the nominal decomposition pathway $\lambda_{\text{nom}}$ is unsound: a non-nominal competing assemblage with higher nominal energy but larger uncertainty weight $w_i$ can undercut the candidate at a strictly smaller error radius $\varepsilon^*(x)$, causing fixed-pathway analyses to overestimate robustness. In one JARVIS example the overestimate is 52.48%.
3. **Numerical sensitivity.** Near a tie, a small numerical error can change the sign of a stability margin. Checking an exact witness resolves this arithmetic question for the supplied input. Comparisons with database metadata require a separate check of units, reference states and competitor pools.

CertMat uses HiGHS to search for candidate solutions and reconstructs witnesses with rational arithmetic. The Python pipeline can invoke Z3 as a fallback. The compiled Lean 4 checker tests the serialized witnesses independently of the search (Figure 1).

### 1.1 Related Work

- **High-Throughput DFT Catalogs and ML Crystal Discovery.** Large computational repositories such as the Materials Project [5], NIST JARVIS-DFT [2, 3], and WBM [4] established convex-hull stability ($E_{\text{hull}}$) and mechanical stiffness screening as standard community benchmarks, later extended to millions of ML-guided candidates by GNoME [1] and standardized in Matbench Discovery [6]. We examine how changing the competitor pool affects stability and how to check individual witnesses.
- **Thermodynamic Uncertainty and Functional Transferability.** Sun et al. [7] quantified the thermodynamic scale of crystalline metastability across DFT chemistries, while Wang et al. [8] introduced empirical GGA/GGA+U mixing correction uncertainties (MP2020) and Kingsbury et al. [9] benchmarked systematic r2SCAN-versus-SCAN shifts. Bartel [10] reviewed the fundamental role of reference-state cancellation and polymorph competition in inorganic stability predictions. Contemporaneously, Aduru [15] analyzed chemistry-resolved disagreement between Materials Project-compatible PBE(+U) and r2SCAN stability verdicts across 139,541 GNoME crystals (including a 117,018-material hull-proximity model). CertMat complements such empirical functional-disagreement analyses by formalizing the algebraic invariance and worst-case interval theorems in Lean 4 (Theorems 1-3), computing exact rational Charnes-Cooper destabilization radii [12] in Python and checking serialized fixed-width witnesses in Lean, and extending formal auditing to WBM batch-hull collapse, JARVIS-DFT forensics, and $6\times 6$ Born/Mandel elastic stability.
- **Elastic Born Stability and Tensor Symmetry.** Mouhat and Coudert [11] unified necessary and sufficient Born stability conditions across crystal classes, while standard high-throughput portals expose raw $6\times 6$ Voigt stiffness matrices without formal positive-definiteness or perturbation-margin certificates. CertMat supplies exact rational $LDL^T$ certificates, constructive strain counterexamples, and bidirectional pure-rational SO(3)-invariant Mandel/Kelvin Frobenius-Weyl certificates.
- **Formal Verification in Scientific Computing.** Automated SMT solvers such as Z3 [13] and dependent-type proof assistants such as Lean 4 [14] are widely used in software and mathematics verification, but have seen little adoption in high-throughput computational materials science. CertMat separates search, exact witness construction, and Lean checking. Section 3 distinguishes evaluation counts from certificate counts.

---

## 2. Mathematical Framework and Machine-Checked Lean 4 Kernel

The four theorem families and executable certificate checkers use Lean 4.16.0 without Mathlib. The release scans the source and runs `#print axioms` on 53 designated theorems. This review separately checked all 133 public theorem and lemma declarations in the six `CertMat` modules. Both checks found only subsets of `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`. This result concerns the stated propositions and their formal assumptions.

### 2.1 Theorem 1: Farkas Primal-Dual Soundness for Phase Stability

Let $c_i \in \mathbb{Q}_{\ge 0}^E$ ($i = 1, \dots, m$) and $c_x \in \mathbb{Q}_{\ge 0}^E$ be normalized atomic compositions ($\sum_e c_{ie} = \sum_e c_{xe} = 1$, verified inside Lean by `checkNormalizedComps`) with per-atom energies $E_i, E_x \in \mathbb{Q}$. A composition-conserving decomposition $\lambda \in \mathbb{Q}_{\ge 0}^m$ satisfies $\sum_{i=1}^m \lambda_i c_{ie} = c_{xe}$ for all $e$, which automatically implies $\sum_i \lambda_i = 1$ (`valid_decomp_sum_one`).

- **Theorem 1a (Primal Instability, `farkas_primal_unstable_excludes_dual`)**: A valid decomposition $\lambda$ with $\sum_i \lambda_i E_i < E_x$ certifies strict instability for the supplied energies and competitors and rules out any dual certificate $\mu$ with margin $\delta \ge 0$.
- **Theorem 1b (Dual Stability with Non-Negative Margin, `farkas_dual_stable_sound`, `checkDualStable_on_hull_sound`)**: A chemical potential $\mu \in \mathbb{Q}^E$ satisfying $\delta \ge 0$, $\mu \cdot c_i \le E_i$ ($\forall i$), and $E_x + \delta \le \mu \cdot c_x$ certifies $\sum_i \lambda_i E_i \ge E_x + \delta \ge E_x$ for **every** valid decomposition $\lambda$. The checker `checkDualStable` tests $\delta \ge 0$ separately from the inequalities in `DualStableCert`.
- **Theorem 1c (Exact Margin Tightness & Uniqueness, `farkas_exact_margin`, `farkas_exact_margin_unique`)**: Simultaneous attainment of a dual certificate $(\mu, \delta)$ and a valid decomposition $\lambda^*$ with $\sum_i \lambda^*_i E_i = E_x + \delta$ uniquely determines the exact convex hull margin.

### 2.2 Theorem 2: Exact Cancellation of Correlated Elemental Reference Errors

Modeling true formation energies as $E_i^{\text{true}} = E_i + \sum_{e=1}^E c_{ie}\delta\mu_e + \eta_i$ and $E_x^{\text{true}} = E_x + \sum_{e=1}^E c_{xe}\delta\mu_e + \eta_x$:

- **Theorem 2a (`ref_error_exact_cancellation`)**: For every valid decomposition $\lambda$,
  $$E_x^{\text{true}} - \sum_{i=1}^m \lambda_i E_i^{\text{true}} = \left(E_x - \sum_{i=1}^m \lambda_i E_i\right) + \left(\eta_x - \sum_{i=1}^m \lambda_i \eta_i\right).$$
  The composition-linear elemental shift $\delta\mu$ cancels identically to zero.
- **Theorem 2b & Corollary 2c (`ref_error_dual_invariance`, `only_residual_error_flips_stability`)**: When $\eta = 0$, shifting $\mu' = \mu + \delta\mu$ preserves the exact stability margin $\delta$ for arbitrarily large $\delta\mu$. Only the residual contrast enters the decomposition. This identity does not imply that residuals are uncorrelated.

### 2.3 Theorem 3: Heterogeneous Interval Robustness, Exact $\varepsilon^*(x)$, and Phase Switching

Over a heterogeneous uncertainty hyperbox $E_i^{\text{true}} \in [L_i, U_i]$, $E_x^{\text{true}} \in [L_x, U_x]$ constructed inside the Lean TCB from nominal energies $(E_i, E_x)$, non-negative weights $(w_i, w_x)$, and radius $\varepsilon \ge 0$ ($L_i = E_i - \varepsilon w_i$, $U_i = E_i + \varepsilon w_i$):

- **Theorems 3a-3b (`interval_robust_stable_universal`, `interval_robust_unstable_universal`, `checkIntervalStableFromNominal_sound`, `checkIntervalUnstableFromNominal_sound`)**: A single dual certificate $\mu$ at the worst-case corner $(U_x, L)$ with $\delta \ge 0$ proves stability throughout the box. A primal witness $\lambda$ at $(L_x, U)$ proves instability throughout it. Lean quantifies over rational energies and coefficients. The same inequalities extend to real values outside Lean.
- **Theorems 3c-3d (`critical_radius_lower_bound`, `critical_radius_upper_bound_ineq`, `critical_radius_unique`, `interval_fragile_destab_flip_witness`, `interval_fragile_stab_flip_witness`)**: Parameterizing $w_i, w_x \ge 0$, the finite signed critical radius is minimized over $\Lambda_+(x)$, the feasible decompositions with positive denominator
  $$r^*(x) = \min_{\lambda \in \Lambda_+(x)} \frac{\sum_{i=1}^m \lambda_i E_i - E_x}{w_x + \sum_{i=1}^m \lambda_i w_i}, \qquad \varepsilon^*(x) = |r^*(x)|.$$
  Applying the **Charnes-Cooper transformation** $t = (w_x + \sum_i \lambda_i w_i)^{-1} > 0$, $y_i = t\lambda_i$ yields a single exact rational linear program:
  $$\min_{y \ge 0,\; t \ge 0} \sum_{i=1}^m E_i y_i - E_x t \quad \text{s.t.} \quad \sum_{i=1}^m c_{ie} y_i - c_{xe} t = 0\;(\forall e), \quad \sum_{i=1}^m w_i y_i + w_x t = 1.$$
  Because $\sum_e c_{ie} = 1$, $t = 0$ forces $y = 0$, violating the weight normalization constraint; hence $t > 0$ holds automatically without strict-inequality infinitesimal artifacts. Partial or total zero-weight decompositions are handled explicitly: zero-weight strictly unstable decompositions yield $r^* = -\infty$, while zero-weight ties ($E^T\lambda = E_x$ with denominator $0$) cannot strictly destabilize $x$ under the non-strict $\le$ stability convention and therefore do not truncate positive-denominator pathways (yielding $r^* = +\infty$ if no positive-weight pathway exists). Constructive `INTERVAL_FRAGILE_DESTAB` and `INTERVAL_FRAGILE_STAB` certificates check the nominal verdict and an opposite verdict at an admissible corner. At the critical radius equality can leave a nominally stable phase tied. Under uniform weights ($w_i = w_x = 1$), `valid_decomp_sum_one` gives $w_x + \sum_i \lambda_i w_i = 2$, so $\varepsilon^*_{\text{unif}}(x) = |\text{margin}(x)| / 2$. Under heterogeneous weights, whenever $\lambda_{\text{adv}}$ attains a strictly smaller critical scale than a fixed nominal decomposition $\lambda_{\text{nom}}$, **Phase Switching** occurs.

### 2.4 Theorem 4: Exact Rational Born Stability, Voigt/Mandel Weyl Robustness, and Fragility Witnesses

Let $C_{\mathrm{raw}} \in \mathbb{Q}^{6\times 6}$ be the input Voigt stiffness matrix and set $C = C_{\text{sym}} = \frac{1}{2}(C_{\mathrm{raw}}+C_{\mathrm{raw}}^T)$.

- **Theorems 4a-4b (`born_pd_of_ldlt`, `not_born_pd_of_witness`)**: Exact rational $C = L\operatorname{diag}(d)L^T$ ($L$ unit lower-triangular, $d_k > 0$) certifies $v^T C v > 0$ for all $v \ne 0$. Conversely, any non-positive pivot $d_k \le 0$ constructs an exact nonzero strain counterexample $v \in \mathbb{Q}^6$ via back-substitution on $L_{0..k}^T u = e_k$ satisfying $v^T C v = d_k \le 0$. By Sylvester's law of inertia, $C_{\text{Voigt}} \succ 0 \iff C_{\text{Mandel}} = D C_{\text{Voigt}} D \succ 0$ ($D = \operatorname{diag}(1,1,1,\sqrt{2},\sqrt{2},\sqrt{2})$).
- **Theorems 4c-4d (Voigt Weyl Robustness & Constructive Rank-1 Fragility, `shifted_ldlt_frob_robust_born`, `shifted_ldlt_rayleigh_robust_born`, `weyl_fragile_of_witness`)**: Shifted rational $LDL^T$ on $C - \lambda_0 I$ with $0 \le \delta \le \lambda_0$ certifies $C + \Delta C \succ 0$ for all perturbations with $\|\Delta C\|_F \le \delta$ (or Rayleigh bound $-\delta\|v\|_2^2 \le v^T\Delta C v$). Conversely, `WEYL_FRAGILE` witnesses ($v \ne 0$, $v^T C v \le \delta \|v\|_2^2$) constructively synthesize a symmetric rank-1 perturbation $\Delta C = -\delta (vv^T / \|v\|_2^2)$ with $\|\Delta C\|_F = \|\Delta C\|_2 = \delta$ breaking Born stability.
- **Theorem 4e (Pure-Rational SO(3)-Invariant Mandel/Kelvin Frobenius-Weyl Robustness & Constructive Fragility, `weighted_cauchy_schwarz`, `weighted_shifted_ldlt_frob_robust_born`, `checkMandelWeylRobustBorn_frob_sound`, `weighted_weyl_fragile_of_witness`, `checkMandelWeylFragile_sound`)**: Because Voigt Frobenius norms are not SO(3) rotation-invariant, we formalize both directions of Mandel/Kelvin perturbation robustness without irrational $\sqrt{2}$ using reciprocal rational weights $s = (1,1,1,1/2,1/2,1/2)$ and $r = (1,1,1,2,2,2)$ ($s_i r_i = 1$). A shifted $LDL^T$ certificate on $C_{\text{Voigt}} - \lambda_0 \operatorname{diag}(s)$ certifies $v^T C v > \lambda_0 \|v\|_s^2$ (`checkMandelWeylRobustBorn_sound`), and our mechanized pure-rational weighted Cauchy-Schwarz inequality proves that for **every** perturbation $\Delta C$ with squared SO(3)-invariant Mandel Frobenius norm $\|D\Delta C D\|_F^2 = \sum_{i,j} r_i r_j (\Delta C_{ij})^2 \le \delta^2$ ($0 \le \delta \le \lambda_0$), $C + \Delta C \succ 0$ holds unconditionally (`checkMandelWeylRobustBorn_frob_sound`). Conversely, a `MANDEL_WEYL_FRAGILE` witness ($v \ne 0$, $v^T C v \le \delta \|v\|_s^2$) constructively synthesizes the symmetric rank-1 rational perturbation $\Delta C_{ij} = -(\delta / \|v\|_s^2)(s_i v_i)(s_j v_j)$ satisfying exact $\|D\Delta C D\|_F^2 = \delta^2$ and $v^T(C + \Delta C)v \le 0$ (`checkMandelWeylFragile_sound`).

The Lean statements use rational strains. Extension to real strains and the identification of the weighted norm with a rotation-invariant Mandel norm are mathematical steps outside the kernel.

### 2.5 Hybrid Exact Solver Architecture (`certmat/`)

`certmat/exact_lp.py` combines a fast HiGHS active-basis recovery path (reconstructing exact `Fraction` primal/dual solutions via Gauss-Jordan elimination and verifying primal feasibility, dual feasibility, and strong duality with zero tolerance) with an exact Z3 SMT/Optimize fallback for degenerate polytopes (invoked on 0.04%-2.36% of phases across individual sub-audits, or 0.06%-2.36% in the grouped table below; any failed verification raises a fatal exception).

![Figure 1: CertMat Verification Architecture](figures/fig5_certmat_architecture.png)
*Figure 1. The compiled checker tests rational certificate records. Python checks selected records against raw inputs. Competitor selection and aggregate statistics remain outside Lean.*

---

## 3. Experimental Setup, Datasets, and Verification Scope

Four public phase tables have source-pinned SHA-256 checksums in `certmat/datasets.py` and `data/dataset_manifest.json`. Their 1,044,460 rows include 117,043 common GNoME IDs. The GNoME union has 576,552 IDs, giving at most 927,417 IDs before structural deduplication. Counting both matched runs adds 234,086 evaluations. One JARVIS entry has no competitor. The competed total is 1,278,545 candidate–pool evaluations, each of which may require several solver calls. Sensitivity runs and alternative pools are separate.

| Dataset | Scope | Entries Audited | Competed LP / Elastic | Z3 Fallback | Lean 4 `certmat-check` TSV Verified |
| :--- | :--- | ---: | ---: | ---: | ---: |
| **NIST JARVIS-DFT 3D** (`jdft_3d.json`) | Formation energies + 5 references | 93,902 | 93,901 (+1 uncompeted) | 864 (0.92%) | 5,000 / 5,000 (100.0%) |
| **NIST JARVIS-DFT 3D Elastic** | Valid finite $6\times 6$ tensors (179 malformed skipped) | 34,323 | 34,323 | N/A (exact $LDL^T$) | 39,619 primary/Voigt + 25,729 Mandel (100.0%) |
| **Matbench Discovery WBM** (`wbm_summary.csv.gz`) | Intra-catalog MP2020-corrected hull | 256,963 | 256,963 | 3,271 (1.27%) | 5,000 / 5,000 (100.0%) |
| **GNoME PBE Full** (`stable_materials_summary.csv`) | Intra-catalog PBE hull + external MP/OQMD margins | 554,054 | 554,054 | 13,090 (2.36%) | 5,000 / 5,000 (100.0%) |
| **GNoME r2SCAN Full** (`stable_materials_r2scan.csv`) | Intra-catalog r2SCAN hull | 139,541 | 139,541 | 116 (0.08%) | 5,000 / 5,000 (100.0%) |
| **GNoME Matched PBE-r2SCAN** | Exact 1:1 sub-hull (117,043 x 2) + external proxy | 234,086 | 234,086 | 129 (0.06%) | 5,000 PBE + 5,000 r2SCAN (100.0%) |
| **Total** | **Phase and elastic runs** | **1,312,869** | **1,278,545 LP + 1 uncompeted + 34,323 elastic** | **17,470 (1.37% LP)** | **95,348 / 95,348 TSV records** |

**Verification scope.** The six phase files contain 5,000 records each. For a run of $n$ candidates the code takes the first 5,000 positions of the sequence $0,s,2s,\ldots$, with $s=\lfloor n/5000\rfloor$. These systematic samples cover 30,000 of 1,278,545 competed evaluations (2.35%). The remaining 1,248,545 have Python exact-arithmetic checks reported by the pipeline. Lean checks the 1$\times$ heterogeneous verdicts in the phase files. The files do not encode the nominal margin, every critical radius, the uniform tiers or switching counts as separate proofs. The elastic files contain 65,348 records for 34,323 tensors. An ID can occur at multiple thresholds and in both metrics.

**Competitor pools.** The JARVIS phase audit uses `formation_energy_peratom` and adds five zero-energy unary references (Br, Ce, Gd, I, Re). GNoME and WBM use within-catalog competitors plus the indicated reference vertices. Adding competitors while retaining existing energies can only lower or preserve the minimum competing energy and the signed stability margin. Strict nominal instability persists. A Fragile label can change to robust instability, so the fraction labeled Fragile need not increase.

**Uncertainty Models and Elemental-Reference Ablation:** We evaluate uniform error radii $\varepsilon \in \{10, 25, 50\}$ meV/atom, a predefined composition-based stress-test profile (`HETERO_CHEM_PROFILE`: 10 meV elemental reference, 15 meV intermetallic, 25 meV chalcogenide/pnictide, 30 meV main-group halide/oxide, 35 meV GGA+U transition-metal non-oxide, 45 meV f-block non-oxide, 50 meV GGA+U oxide/fluoride, 55 meV f-block oxide/fluoride), a zero-elemental-reference ablation (`HETERO_CHEM_ZERO_ELEM_PROFILE`, $\sigma_{\text{elem}} = 0$ reflecting $\Delta H_f = 0$ by definition), and 5-fold out-of-sample Theorem-2 residual calibration. Labels follow element membership, without checking actual DFT+$U$ execution. The intermetallic label is a catch-all class. `HETERO_CHEM_PROFILE` defines a sensitivity analysis. Physical coverage must be checked separately.

**Independent checks for this review.** A separate implementation parsed the public inputs, solved nominal hulls by integer simplex and minimized critical ratios by Dinkelbach iteration with rational arithmetic. It first checked 373 distinct matched candidates using the full matched competitor pools, then recomputed both nominal margins and the PBE risk scores for all matched IDs. It assigned half credit to tied scores in ROC AUC. Additional checks used exact decimal residuals for JARVIS, nominal LPs for the static-stable WBM subset and leading principal minors for the elastic tests. These checks do not import CertMat solvers or checkers.

---

## 4. Results

### 4.1 Theorem 2 Linear-Shift Projection and GNoME PBE-vs-r2SCAN Cross-Validation

Across all **117,043** matched GNoME entries with both PBE and r2SCAN formation energies, in-sample orthogonal least-squares projection $\Delta E_f(\text{r2SCAN}-\text{PBE}) = \sum_e c_{ie}\delta\mu_e + \eta_i$ (full rank 83 across 83 elements, condition number 697.3) illustrates the magnitude of linear reference-shift cancellation from Theorem 2 (note that OLS does not isolate physical error provenance, and 78 of 83 fitted elemental shifts $|\delta\mu_e|$ exceed the 10 meV elemental sensitivity width):

- **Raw formation-energy discrepancy**: MAE = **78.90 meV/atom**, RMSE = **101.03 meV/atom**.
- **Composition-orthogonalized residual $\eta_i$**: MAE = **30.96 meV/atom** (**60.76% reduction**), RMSE = **50.65 meV/atom**, with composition-linear elemental shifts accounting for **$R^2 = 73.51\%$** of total variance.
- **Chemistry-specific residuals** (chemistry table below, $\eta$ MAE/p75 over all $N=117,043$ matched entries; $N$, OOS coverage, and flip rates over $N=116,988$ primary-column external PBE-stable phases; `... MP` cohort has $N=117,018$): `ggau_oxide_fluoride` exhibits a residual MAE of **94.65 meV/atom** (4.75x larger than `intermetallic` at **19.93 meV/atom**), accompanied by different external r2SCAN flip rates (**39.09%** vs. **7.16%**; severe $>25$ meV flip rate **18.28%** vs. **0.30%**, a **60x** disparity).

| Chemistry Class | Matched PBE-Stable (Ext.) | Residual $\eta$ MAE (meV) | Residual p75 (meV) | OOS fixed-width coverage ($\lvert\eta\rvert\le w$) | External r2SCAN Flip (>0) | External Severe Flip (>25 meV) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `intermetallic` | 12,157 | 19.93 | 26.37 | 46.22% | 7.16% | 0.30% |
| `chalcogenide_pnictide` | 7,059 | 28.38 | 38.13 | 58.58% | 7.28% | 0.86% |
| `f_block_non_oxide` | 70,913 | 24.86 | 32.00 | 85.34% | 11.64% | 2.60% |
| `halide_oxide_main` | 4,821 | 65.38 | 98.58 | 33.29% | 16.08% | 3.82% |
| `f_block_oxide_fluoride` | 6,658 | 67.86 | 92.88 | 55.48% | 17.23% | 4.96% |
| `tm_non_oxide` | 13,236 | 33.73 | 43.67 | 67.91% | 24.36% | 10.16% |
| `ggau_oxide_fluoride` | 2,144 | 94.65 | 132.13 | 35.07% | **39.09%** | **18.28%** |
| **All Matched (Primary Ext. PBE-Stable)** | **116,988** | **30.96** | — | **72.92%** | **13.35%** | **3.58%** |

On the primary proxy cohort, held-out single-entry residual coverage was 72.92% for the fixed profile and 74.97% and 89.99% for fitted p75 and p90 widths. These pooled proportions cannot establish joint coverage of all hull vertices. In particular, 78 of the 83 fitted elemental shifts exceed the 10 meV/atom width in absolute value, while the matched hulls fix elemental vertices at zero.

**Matched thresholds and rankings.** Among 117,043 matched entries, 116,877 were nominally stable on the PBE sub-hull. A flip means strict instability on the r2SCAN sub-hull using the same IDs. There were 5,231 flips. The fixed heterogeneous rule flagged 43,072 entries. Its risk ratio is the within-rule contrast $(4{,}891/43{,}072)/(340/73{,}805)=24.65$. The two risks were 11.36% and 0.46%. The uniform 25 meV/atom rule flagged 35,972 entries. At these thresholds the heterogeneous rule captured 129 more flips in aggregate and flagged 6,971 more non-flips.

A smaller heterogeneous critical scale or uniform half-margin indicates higher risk. The Fragile thresholds are strictly below 1 and strictly below the specified uniform radius, respectively. Their ROC AUCs were 0.8948 and 0.8969, respectively (heterogeneous minus uniform, $-0.0021$). Changing the uniform cutoff changes its risk ratio without changing its ranking. The underlying labels are computational hull verdicts.

In the comparison with `Decomposition Energy Per Atom All`, 154 internally unstable entries had a nonpositive official value. The maximum excess was 0.075 meV/atom and none exceeded 0.5 meV/atom. The intervals on individual matched AUCs below use 300 row resamples. Paired intervals for held-out calibration use 1,000 chemical-system resamples.

| Validation Regime & Model | Robust or low-risk flip rate | Fragile or high-risk flip rate | Relative Risk | Flip Recall | ROC-AUC (95% CI / Notes) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| **(A) Matched 117k Exact LP (>0, $N=116,877$, 5,231 flips)** | | | | | |
| Uniform 10 meV Exact LP | 1.14% (1,068/93,761) | 18.01% (4,163/23,116) | 15.81x | 79.58% | 0.8969 (0.8939-0.9001) |
| Uniform 25 meV Exact LP | 0.58% (469/80,905) | 13.24% (4,762/35,972) | 22.84x | 91.03% | 0.8969 (0.8939-0.9001) |
| Uniform 50 meV Exact LP | 0.26% (171/65,591) | 9.87% (5,060/51,286) | 37.84x | 96.73% | 0.8969 (0.8939-0.9001) |
| Fixed heterogeneous LP | **0.46%** (340/73,805) | 11.36% (4,891/43,072) | 24.65x | 93.50% | 0.8948 (0.8917-0.8978) |
| **GroupKFold Exact LP ($N=9,989$, 9,450 systems, 432 flips, fixed hull)** | | | | | |
| Uniform Exact LP (>0 / >25 meV) | — | — | — | — | 0.8965 / 0.7129 |
| OOS Emp-MAE Exact LP (>0 / >25 meV) | **0.41%** (28/6,857) | 12.90% (404/3,132) | **31.59x** | 93.52% | 0.8982 / 0.7204 ($\Delta$ CI straddles 0) |
| OOS Emp-MAE Zero-Elem Ablation ($\sigma_{\text{elem}}=0$) | 0.46% (32/6,890) | 12.91% (400/3,099) | 27.79x | 92.59% | 0.8966 / 0.7124 |
| **(B) External Proxy (`Decomp Energy`, $N=116,988$, uncertified)** | | | | | |
| Uniform Proxy 25 meV (>0 / >25 meV) | 4.34% / 2.02% | 16.60% / 4.14% | 3.82x / 2.05x | 91.39% / 85.04% | 0.7061 / 0.5959 |
| Fixed Hetero Proxy (>0 / >25 meV) | **3.00%** / **1.42%** | 15.33% / 3.99% | **5.10x** / **2.81x** | **96.40%** / **93.65%** | 0.7117 / 0.6172 |
| OOS Emp-MAE Proxy (Chem-Sys GroupKFold, >0 / >25) | 3.46% / 1.53% | 16.38% / 4.21% | 4.74x / 2.74x | 93.94% / 89.98% | **0.7242** / **0.6402** (paired intervals below) |
| Supervised Baseline: Margin + Class One-Hot LogReg | — | — | — | — | **0.7388** / **0.7270** (uses flip labels) |

**Held-out width calibration.** A separate analysis split chemical systems into five folds and selected 2,000 entries per fold at a deterministic stride. After excluding nominally unstable PBE entries, 9,989 remained across 9,450 systems, including 432 flips. Widths were estimated on the other folds. Competitors came from the fixed matched catalog throughout. The calibrated rule gave 404/3,132 versus 28/6,857 flips (risk ratio 31.59). Its AUC was 0.8982 versus 0.8965 for the uniform margin. The paired difference of $+0.0017$ had a 95% chemical-system bootstrap interval of $[-0.0002,+0.0037]$ (1,000 resamples). This interval includes zero. Setting the elemental width to zero gave a risk ratio of 27.79 and AUC 0.8966.

**External proxy.** A separate analysis uses the published `Decomposition Energy Per Atom` column for each functional. Eligible PBE values are nonpositive and a positive r2SCAN value defines a flip. The proxy divides the PBE margin by twice the candidate's class width. It has no external competitor list or Lean certificate. On 116,988 eligible entries it flagged 98,246 (83.98%), with 15.33% precision, 17.93% specificity, 96.40% recall and a risk ratio of 5.10. The `... MP` column gave 6.20 and 97.46% recall on 117,018 entries.

For the primary proxy, held-out calibration increased AUC from 0.7061 to 0.7242 for any flip (paired difference $+0.0180$, 95% interval $[+0.0162,+0.0200]$) and from 0.5959 to 0.6402 for flips above 25 meV/atom ($+0.0443$, $[+0.0404,+0.0482]$). Differences use unrounded scores. A logistic baseline trained on flip labels scored 0.7388 and 0.7270. These proxy results address a different endpoint from the matched LP analysis.

**Full GNoME PBE (554,054) and r2SCAN (139,541) Audits:**
- On **GNoME PBE (554,054 entries)**, the median official external stability margin is **24.0 meV/atom** on `Decomposition Energy Per Atom` (proxy fragility: **42.90%** at 10 meV, **77.38%** at 25 meV, **93.11%** at 50 meV), **21.7 meV/atom** on `... MP` (**80.34%** at 25 meV), and only **15.5 meV/atom** on `... MP OQMD` (**88.68%** at 25 meV, **96.89%** at 50 meV).
- On the exact intra-catalog GNoME PBE hull, **416,084** entries are nominally stable and **137,970 (24.90%)** are nominally unstable—**99.60%** of which lie within 1 meV of the intra-catalog hull (median $E_{\text{hull}} = 0.309$ meV, p95 = 0.900 meV, max = 1.117 meV, using the 4-decimal input CSVs, with **0 monotonicity violations** $>0.5$ meV against `Decomposition Energy Per Atom All`, max excess 0.200 meV). Among the 416,084 nominally stable phases, **12,461 (2.99%)** exhibit heterogeneous *Phase Switching* (**59** critical Robust-to-Fragile reversals; max overestimation **34.48%** in `a403464fde` $\text{Gd}_2\text{Ru}_4\text{Y}_{10}$, where naive scale 1.2056 collapses to true scale 0.8965).
- On **GNoME r2SCAN (139,541 entries)**, **131,784** are nominally stable (**42,653 / 32.37%** fragile at 25 meV; **51,345 / 38.96%** fragile under heterogeneous weights; **4,552 / 3.45%** Phase Switching with **27** critical flips and max overestimation **50.52%** in `32d32e7908` $\text{C}_2\text{CeFe}_2$), with **0 violations above 0.5 meV/atom** against `Decomposition Energy Per Atom All`.

![Figure 2. Residuals, external flip rates and matched-hull ranking](figures/fig1_gnome_theorem2_and_crossval.png)
*Figure 2. (a) In-sample formation-energy residuals across 117,043 matched entries and external flip rates among 116,988 eligible entries. TM denotes selected transition metals. (b) Threshold summaries and score rankings for the matched LP cohort and a separate fixed-catalog calibration subset.*

### 4.2 NIST JARVIS-DFT 3D Phase Audit & Published `ehull` Snapshot Forensics

Auditing all **93,902** JARVIS-DFT 3D entries on the formation-energy hull augmented with five zero-energy unary references (**93,901** competed phases + **1** uncompeted single-element phase explicitly separated as `Uncompeted_Elemental`; 0.92% Z3 fallback):

- **25,908** nominally stable and **67,993** nominally unstable phases (14,185 same-composition polymorph decompositions, 53,808 cross-composition; 1,240 exact zero-margin boundaries).
- Among the 25,908 nominally stable phases, **11,473 (44.28%)** are fragile at 10 meV/atom, **18,074 (69.76%)** at 25 meV/atom, **22,479 (86.76%)** at 50 meV/atom, and **19,706 (76.06%)** under the default heterogeneous profile (leaving **6,202** robustly stable). Under the **zero-elemental-reference ablation** ($\sigma_{\text{elem}} = 0$), fragility shifts by only **-0.70 percentage points** to **19,524 (75.36%, 6,384 robust)** while Phase Switching rises from **921 (3.55%)** to **1,232 (4.76%)**, showing a modest change in aggregate fragility under this specific ablation.
- Under default heterogeneous weights, **921 (3.55%)** nominally stable phases undergo *Phase Switching* (**17** critical Robust-to-Fragile reversals; conditional median overestimation 2.34%, p90 10.99%, max **52.48%** in `JVASP-14649` $\text{NpCo}_2$, with scales 1.6514 and 1.0830 for that example, and critical reversals in `JVASP-106241` $\text{Eu}_2\text{Mg}$ [1.2397 to 0.9520] and `JVASP-41183` $\text{MnGeRu}_2$ [1.0307 to 0.8050]).
- **Theorem 2 Reference-Consistency Audit on JARVIS**: Regressing `optb88vdw_total_energy - formation_energy_peratom` on compositions across all 93,902 phases achieves $R^2 = 0.999941$ (residual median 0.54 meV, MAE 3.06 meV; 1,540 phases with $>50$ meV residual in this fit). On a systematic 1,000-phase sample without added unary vertices, the absolute differences between the two margins had median **0.005 meV/atom**, 95th percentile 2.877 meV/atom and maximum 417.4 meV/atom.

**Snapshot observation.** In `jdft_3d-9-24-2025.json` (Figshare file 64391379), 63,386 of 93,902 finite `ehull` values exceed 1 eV/atom. The overall median is 1.7189 eV/atom and the median among exceedances is 2.3859 eV/atom. The exceedances include 16,898 of 25,908 entries classified as stable on the augmented formation-energy hull. This comparison depends on the chosen pool. The raw count also includes 50 of 915 unary entries, for which division by $N_{\mathrm{fu}}=1$ has no effect. For example, `JVASP-1759` has a published value of 5.2986 eV/atom. The count alone cannot identify erroneous entries.

**Scaling hypothesis.** Of 92,987 multinary entries, 32 containing Gd lack a unary reference. On the remaining 92,955, let $N_{\mathrm{fu}}$ be the atom count in the reduced formula and $u_e$ the minimum `optb88vdw_total_energy` for unary element $e$. We compared the published value to $E_{\mathrm{optB88}}/N_{\mathrm{fu}}-\sum_e c_e u_e$. The median absolute residual was 0.00677 eV/atom, versus 2.6047 without the extra division and 2.1078 with reference values sampled with replacement (seed 2026). The model uses a weighted sum of unary minima. It does not reconstruct the upstream hull or establish which operation generated the field.

**Threshold arithmetic.** With the published decimal inputs treated exactly, 78,751 of 92,955 absolute residuals (84.72%) are strictly below 0.05 eV/atom. At the stricter cutoff of 0.01 eV/atom the exact count is 61,983 (66.68%). Nine residuals equal 0.01 exactly. The released binary64 calculation places seven of these just below the cutoff, yielding 61,990 (66.69%). The threshold discrepancy leaves the reported median and the 0.05 count unchanged at the displayed precision.

| Forensic Hypothesis / Control ($N = 92,955$ multinaries) | Median Abs. Residual vs. Published `ehull` | Match $< 0.01$ eV | Match $< 0.05$ eV |
| :--- | ---: | ---: | ---: |
| **Second-division hypothesis: $(E_{\text{optB88}}/N_{\text{fu}}) - \sum_e c_e u_e$** | **0.00677 eV/atom** | **66.68% (61,983)** | **84.72% (78,751)** |
| Negative control 1 (no extra $1/N_{\text{fu}}$ division) | 2.6047 eV/atom | 0.18% | 0.95% |
| Negative control 2 (elemental references drawn with replacement) | 2.1078 eV/atom | 0.22% | 1.20% |

Four selected near-zero-residual examples are `JVASP-106708`, `JVASP-15157`, `JVASP-13318` and `JVASP-152492`. The selection required nominal stability, a margin above 20 meV/atom and published `ehull` above 1 eV/atom, followed by ranking on absolute residual. These are illustrations selected for close agreement.

The snapshot SHA-256 starts with `9dacb55ac8371c`. The [issue report](https://github.com/usnistgov/jarvis/issues/343) documents a proposed mechanism. The release script `scripts/repro_jarvis_ehull_bug.py` uses binary64 and labels its random draw a permutation. Its code samples with replacement.

**Within-composition check.** For this review we also grouped multinary entries by reduced composition, independently of the unary references. The 14,501 groups with at least two entries contain 42,255 records. In every group the range of $h-E_{\mathrm{optB88}}/N_{\mathrm{fu}}$ was at most 0.0001 eV/atom, where $h$ denotes published `ehull`. Only 1,454 groups met the same bound for $h-E_{\mathrm{optB88}}$. This comparison removes any common composition-specific offset. It supports the scaling pattern without identifying where it arose.

![Figure 3. JARVIS scaling hypothesis and controls](figures/fig2_jarvis_ehull_forensic.png)
*Figure 3. (a) Published values and scaling predictions across all 92,955 eligible multinary entries. Hexagon colors show counts on a logarithmic scale. (b) Fractions below strict absolute-residual thresholds in eV/atom, calculated from the decimal inputs. The random-reference control draws with replacement.*

### 4.3 Matbench Discovery WBM (256,963 Crystals): Batch Hull Collapse & MP2020 Correction Audit

The static benchmark uses `e_above_hull_mp2020_corrected_ppd_mp` $\le 0$. All four comparisons use the WBM formation energies corrected under MP2020. The WBM pool with synthetic unary references does not contain the complete MP competitor set. The comparisons therefore measure disagreement between specified pools, without tracking an experimental transition. We use the input `unique_prototype` flag to define the subset.

Auditing all **256,963** WBM entries (**215,488** entries flagged as unique prototypes) on their exact intra-catalog MP2020-corrected hull reveals:

- **44,667** nominally stable and **212,296** nominally unstable phases (43,514 same-composition polymorphs, 168,782 cross-composition decompositions). Among nominally stable phases, **32,836 (73.51%)** are fragile at 25 meV and **35,647 (79.81%)** under heterogeneous uncertainties, with **1,439 (3.22%)** Phase Switching detections (**21** critical flips, max overestimation **35.51%** in `wbm-2-50242` $\text{Cr}_4\text{Ge}_4\text{Ti}_4$; critical flips in `wbm-1-20030` $\text{Ge}_6\text{Sb}_6$ and `wbm-1-4121` $\text{B}_2\text{Co}_2\text{Zr}$).
- **Batch-Discovery Hull Collapse Across Four Competitor-Pool Regimes:** Among the **42,688** WBM candidates labeled stable against the *static* MP2020 hull (`e_above_hull_mp2020_corrected_ppd_mp <= 0`):
  1. **Full WBM + 85 Elemental References ($N=42,688$):** **19,894 (46.60%)** become strictly unstable—for the selected minimum-energy decomposition, **12,372 (62.19%)** decompose to a single same-composition polymorph and **7,522 (37.81%)** to cross-composition assemblages (independently, 14,234 candidates have a strictly lower-energy same-composition WBM polymorph); **38,296 (89.71%)** fail heterogeneous robust stability.
  2. **Pure WBM Competitors Only ($N=42,688$, no synthetic elemental refs):** **19,075 (44.68%)** remain strictly unstable (819 collapses depend on added elemental references).
  3. **Unique-Prototype Candidates Scored on Full Augmented Hull ($N=32,805$):** **13,385 (40.80%)** are unstable when filtering candidates after building the full hull (7,235 polymorphs + 6,150 cross-composition).
  4. **Rebuilt Unique-Prototype Hull (215,488 pool, $N=32,805$, retaining elemental refs):** **10,913 (33.27%)** remain strictly unstable when prototype deduplication is applied symmetrically to competitors as well as candidates (2,472 fewer than full-hull filtering; 10,135 / 30.89% without elemental refs).
- **Theorem 2 Decomposition of MP2020 Anion/GGA+U Corrections:** Elemental linear shifts explain $R^2 = 85.04\%$ of `e_correction_per_atom_mp2020` (reducing MAE from 108.22 to 29.62 meV/atom, 72.63% reduction, rank 85, condition number 278.3), yet large non-canceling residuals remain in `ggau_oxide_fluoride` (**279.99 meV/atom MAE**) and `f_block_oxide_fluoride` (**109.87 meV/atom MAE**). This regression alone does not assign a cause to the observed fragility.

![Figure 4: Matbench Discovery WBM Hull Collapse and Cross-Database Phase Switching](figures/fig4_wbm_collapse_and_phase_switching.png)
*Figure 4. (a) Intra-catalog collapse breakdown of 42,688 WBM candidates reported stable against the static MP2020 hull (and 32,805 after unique-prototype deduplication) into same-composition polymorphs vs. cross-composition decompositions. (b) Multi-tier fragility and heterogeneous Phase Switching across all four audited phase databases.*

### 4.4 NIST JARVIS-DFT 3D 6x6 Elastic Tensor Audit (34,323 Crystals)

**Elastic denominators.** Of 93,902 JARVIS entries, 59,400 had no tensor or an empty tensor and 179 failed input validation. After symmetrization, 11,481 of 34,323 valid matrices (33.45%) failed positive definiteness. The other 22,842 are the denominator for perturbation rates. At 5 GPa, 2,643 (11.57%) were fragile in the Voigt metric and 1,517 (6.64%) in the Mandel metric. These are matrix tests conditional on the recorded stiffnesses and perturbation norms. A failed test alone cannot determine whether the physical crystal is unstable or the input is defective.

The 65,348 verified records comprise 39,619 primary and Voigt records plus 25,729 Mandel records. Positive-definite entries can have a certificate at their highest passing threshold and a witness at their first failing threshold. A failure at 1 GPa also counts as a failure at 5 GPa. Across 1, 5 and 10 GPa, Mandel fragility counts are 311, 1,517 and 3,198, compared with 490, 2,643 and 5,296 in Voigt. The 22,531 robust and 3,198 fragile Mandel records can therefore refer to overlapping sets of IDs.

| Metric (JARVIS-DFT 3D Elastic, $N = 34,323$) | Count | Share | Notes / Lean 4 Certificate Kind |
| :--- | ---: | ---: | :--- |
| **Born Positive-Definite ($C_{\text{sym}} \succ 0$)** | **22,842** | **66.55%** | Exact rational $LDL^T$ (`BORN_LDLT` / `WEYL_ROBUST`) |
| **Born Non-Positive-Definite ($\exists v \ne 0,\, v^T C_{\text{sym}} v \le 0$)** | **11,481** | **33.45%** | Exact rational strain witness $v \in \mathbb{Q}^6$ (`BORN_NON_PD`) |
| — Mild instability ($-10 \le \lambda_{\min} \le 0$ GPa) | 3,712 | 32.3% of Non-PD | Eigenvalue bin |
| — Moderate instability ($-50 \le \lambda_{\min} < -10$ GPa) | 3,960 | 34.5% of Non-PD | Eigenvalue bin |
| — Severe instability ($-1000 \le \lambda_{\min} < -50$ GPa) | 3,542 | 30.9% of Non-PD | Eigenvalue bin |
| — Extreme negative eigenvalues ($\lambda_{\min} < -1000$ GPa) | 267 | 2.3% of Non-PD | Severe negative modes (down to $-630,043$ GPa in `JVASP-16801`) |
| **SO(3)-Invariant Mandel Weyl Robust (1 / 5 / 10 GPa)** | **22,531 / 21,325 / 19,644** | **98.64% / 93.36% / 86.00% of PD** | Pure-rational `MANDEL_WEYL_ROBUST` + 3,198 `MANDEL_WEYL_FRAGILE` (fragile: 311 / **1,517** / 3,198) |
| **Voigt Weyl Robust (1 / 5 / 10 GPa)** | 22,352 / 20,199 / 17,546 | 97.85% / 88.43% / 76.81% of PD | `WEYL_ROBUST` + 5,296 `WEYL_FRAGILE` witnesses (fragile: 490 / **2,643** / 5,296) |
| **Matrix Asymmetry ($\|C - C^T\|_\infty > 1$ GPa)** | 598 | 1.74% (0 in PD) | 690 $>0.1$ GPa; 529 $>5$ GPa (max 1,042,642 GPa in `JVASP-71313`) |
| **Combined Crystal Symmetry / Asym. Viol. (>1 GPa, axis-permuted VASP)** | 2,805 | 8.17% (401 / 1.76% in PD) | 2,797 with crystal-system zero/eq. violations + 8 asymmetry-only; 2,516 $>5$ GPa; 2,219 $>10$ GPa |
| **Crystal Symmetry Viol. (>1 GPa, fixed standard axis)** | 5,606 | 16.33% (2,358 / 10.32% in PD) | Upper-bound check before axis-setting/monoclinic-$a$ alignment |
| **Cubic SO(3)-Invariant Mandel Degeneracy Viol. (>1 GPa)** | 1,442 / 9,096 | 15.85% (205 / 3.29% in PD) | Coordinate-free (1,2,3) multiplicity check (147 $>5$ GPa in PD) |

The symmetry analysis assumes **VASP OUTCAR shear ordering** `(XX, YY, ZZ, XY, YZ, ZX)` and identifies a predominant $a$-unique monoclinic setting (3,015 of 3,088 monoclinic entries); we transparently report both fixed-standard violations (5,606 total; 2,358 in PD) and axis-permutation/rhombohedral-[111]-aligned violations (2,805 total; 401 in PD), alongside the completely coordinate-free cubic Mandel eigenvalue degeneracy test (205 Born-PD cubics violating multiplicity by $>1$ GPa). Because Mandel/Kelvin scaling weights shear stiffnesses by $2$ relative to Voigt ($\lambda_{\min}$ median 40.80 GPa vs. 25.86 GPa across Born-PD crystals), the two radii refer to different perturbation sets, while Voigt `WEYL_FRAGILE` witnesses certify worst-case unconstrained symmetric rank-1 perturbations (which need not preserve crystal-class zero patterns).

![Figure 5: JARVIS-DFT 3D Elastic Born, Mandel Weyl, and Symmetry Audit](figures/fig3_jarvis_elastic_born_mandel.png)
*Figure 5. (a) Crystal-system breakdown of 34,323 valid JARVIS elastic tensors into Born non-PD (33.45% overall), Born-PD Mandel-fragile, and Born-PD Mandel-robust (10 GPa). (b) Bidirectional Weyl fragility curves across 1/5/10 GPa comparing unconstrained Voigt and SO(3)-invariant Mandel metrics. (c) Matrix asymmetry and crystal-symmetry violation rates across all valid vs. Born-PD subsets.*

---

## 5. Trusted Computing Base, Scope Boundaries, and Limitations

The verification boundary is defined by the inputs and propositions checked at each step.

1. **Exact Scope of Machine-Checked Lean 4 Certificates:** All **95,348** serialized TSV certificates (65,348 elastic records and six systematic samples of 5,000 phase records each) are machine-verified by the compiled Lean 4 binary `certmat-check` (`leanprover/lean4:v4.16.0`, with incremental `lake build` freshness enforcement in `reproduce_all.py`). For elastic tensors, a Born-PD crystal can have its **highest passing** threshold certificate (`WEYL_ROBUST` at 10/5/1 GPa: 17,546 / 2,653 / 2,153 = 22,352 total; `MANDEL_WEYL_ROBUST` at 10/5/1 GPa: 19,644 / 1,681 / 1,206 = 22,531 total) and, when applicable, its **first failing** constructive rank-1 witness (`WEYL_FRAGILE` at 1/5/10 GPa: 490 / 2,153 / 2,653 = 5,296 total; `MANDEL_WEYL_FRAGILE` at 1/5/10 GPa: 311 / 1,206 / 1,681 = 3,198 total), closing bidirectional Lean 4 certification in both Voigt and Mandel metrics. For phase entries, Lean certifies the 1x heterogeneous interval tri-state (`INTERVAL_STABLE`, `INTERVAL_UNSTABLE`, and two-sided `INTERVAL_FRAGILE_DESTAB` / `INTERVAL_FRAGILE_STAB` flip witnesses carrying both nominal and opposite-corner witnesses) directly from nominal energies, compositions, and weights inside Lean, structurally excluding zero-width false passes. Nominal hull margins, 10/25/50 meV uniform tiers, and *Phase Switching* statistics are verified in Python exact `Fraction` arithmetic (zero floating-point tolerance) rather than exported as separate Lean TSV lines.
2. **TSV Parser, Compiled Execution, and Feasibility Invariant:** As in standard proof-checking pipelines, `Main.lean`'s strict ASCII rational parser (`parseQ`) and Lean's compiled executable runtime form the trusted interface to `CertMat.Checker` (with differential parity verified across all 12 certificate kinds and 34 syntax/semantic/zero-width rejection cases). While `DUAL_STABLE` and `INTERVAL_STABLE` certify universal hyperplane inequalities over all valid decompositions (and strictly require $\delta \ge 0$), feasibility in the serialized phase problems follows from available elemental vertices, checked for the **240 phase records** in the 540-record Python binding sample across all eight TSV files (`verify_certificate_dataset_binding()`, verifying candidate `ex`/`cx`, all competitor rows/energies/weights, elemental-basis coverage for every active element in `cx`, and all 36 symmetrized elastic tensor entries against the raw public datasets).
3. **Solver Degeneracy and Polymorph Pruning Invariants:** On degenerate positive-margin facets with equal-energy optimal decompositions, the nominal decomposition vertex $\lambda_{\text{nom}}$ is solver-selected; hence *Phase Switching* overestimation percentages are conditional on switching and depend on tie-breaking along degenerate faces. Lossless 2-polymorph pruning in `PhaseDiagramIndex` relies on uncertainty widths being functions of composition (chemical class) alone; per-structure heterogeneous weights would require disabling pruning (`prune_polymorphs=False`).
4. **Intra-Catalog Hulls, Transductive CV, and Box Conservatism:** Public GNoME and WBM intra-catalog audits lack external MP/OQMD phases (the margins can decrease when competitors are added), the 10k exact-LP GroupKFold is a transductive fixed-catalog hull evaluation (holding out $\sigma_{\text{class}}$ calibration across chemical systems), and hyperbox intervals certify independent worst-case signs rather than correlated inter-phase covariance ellipses.

---

## 6. Reproducibility

**Release verification.** In a clean copy of tag v2.0.0 with the four pinned inputs and Lean 4.16.0, `python reproduce_all.py --verify-only` checked the input hashes, built the checker, queried the 53 designated theorems, and replayed all eight TSV files in Lean and in the project's separate Python rational checker. Both accepted 95,348 of 95,348 records. The release also passed 15 tests and 55 file-hash checks. Its 540 Python binding checks sample positions within each file, including 240 phase and 300 elastic records. Lean processes the rational records and skips metadata comments. Catalog completeness, the map from IDs to input rows and the measured risk ratios and AUCs are outside the formal guarantee.

**Regeneration limitation.** Verification reads existing summaries. In the v2.0.0 tag, `run_stage_gnome_crossval` refers to an undefined `r2_map` when constructing the population summary. On a 213-pair reproduction the stage wrote both TSV files and then stopped before writing the new summary JSON. The full regeneration path invokes this stage. Version 3 counts distinct r2SCAN IDs before the intersection filter. Both code versions wrote identical TSVs on the small input. Two regenerated runs with the 117,043 matched pairs preserved the reported risk ratio and ROC AUC.

In two patched runs on all 117,043 pairs, both matched TSV files were identical to the archived files. The 5,231 flips, risk ratios and AUCs also agreed. Paths, timings and some least-squares outputs at the last decimal places differed. No end-to-end regeneration was attempted.

**Sensitivity to tied optima.** The archived matched PBE count for Phase Switching was 2,750. The two reruns gave 2,750 and 2,751. At each candidate's minimum nominal energy, we separately minimized and maximized the mean competitor width over decompositions tight at an optimal dual. Four of 116,877 candidates could change switching status under different nominal optima, giving a range of 2,748 to 2,752 switches. For example, `f881c7ef8d` admits fixed-path scales $23/900$ and $23/840$ at the same nominal energy. Its critical scale is $23/900$ in both cases. The heterogeneous label stays Fragile. Across all admissible choices the number of threshold reversals remained 14.

```bash
python reproduce_all.py --verify-only  # Check the unmodified release and its archived results
# Regeneration is a separate path. See the review patch and run notes.
```

The corrected code and manuscript source are at [v3.0.0](https://github.com/sunpunggi1/certmat/tree/v3.0.0). The original source snapshot is [v2.0.0, commit 21876f7201e6](https://github.com/sunpunggi1/certmat/tree/v2.0.0). The archived data and certificates are unchanged.

---

## References

1. Merchant, A., Batzner, S., Schoenholz, S. S., Aykol, M., Cheon, G., & Cubuk, E. D. Scaling deep learning for materials discovery. *Nature* **624**, 80-85 (2023). [DOI: 10.1038/s41586-023-06735-9](https://doi.org/10.1038/s41586-023-06735-9)
2. Choudhary, K. et al. The joint automated repository for various integrated simulations (JARVIS) for data-driven materials design. *npj Computational Materials* **6**, 173 (2020). [DOI: 10.1038/s41524-020-00440-1](https://doi.org/10.1038/s41524-020-00440-1)
3. Choudhary, K. NIST JARVIS-DFT 3D Dataset (`jdft_3d-9-24-2025.json`, Figshare Article 6815699, File ID 64391379). *Figshare* (2025). [DOI: 10.6084/m9.figshare.6815699](https://doi.org/10.6084/m9.figshare.6815699)
4. Wang, H.-C., Botti, S., & Marques, M. A. L. Predicting stable crystalline compounds using chemical similarity. *npj Computational Materials* **7**, 12 (2021). [DOI: 10.1038/s41524-020-00481-6](https://doi.org/10.1038/s41524-020-00481-6)
5. Jain, A. et al. Commentary: The Materials Project: A materials genome approach to accelerating materials innovation. *APL Materials* **1**, 011002 (2013). [DOI: 10.1063/1.4812323](https://doi.org/10.1063/1.4812323)
6. Riebesell, J. et al. A framework to evaluate machine learning crystal stability predictions. *Nature Machine Intelligence* **7**, 836-847 (2025). [DOI: 10.1038/s42256-025-01055-1](https://doi.org/10.1038/s42256-025-01055-1)
7. Sun, W. et al. The thermodynamic scale of inorganic crystalline metastability. *Science Advances* **2**, e1600225 (2016). [DOI: 10.1126/sciadv.1600225](https://doi.org/10.1126/sciadv.1600225)
8. Wang, A. et al. A framework for quantifying uncertainty in DFT energy corrections. *Scientific Reports* **11**, 15496 (2021). [DOI: 10.1038/s41598-021-94550-5](https://doi.org/10.1038/s41598-021-94550-5)
9. Kingsbury, R. et al. Performance comparison of r2SCAN and SCAN metaGGA density functionals for solid materials via an automated, high-throughput computational workflow. *Physical Review Materials* **6**, 013801 (2022). [DOI: 10.1103/PhysRevMaterials.6.013801](https://doi.org/10.1103/PhysRevMaterials.6.013801)
10. Bartel, C. J. Review of computational approaches to predict the thermodynamic stability of inorganic solids. *Journal of Materials Science* **57**, 10475-10498 (2022). [DOI: 10.1007/s10853-022-06915-4](https://doi.org/10.1007/s10853-022-06915-4)
11. Mouhat, F. & Coudert, F.-X. Necessary and sufficient elastic stability conditions in various crystal systems. *Physical Review B* **90**, 224104 (2014). [DOI: 10.1103/PhysRevB.90.224104](https://doi.org/10.1103/PhysRevB.90.224104)
12. Charnes, A. & Cooper, W. W. Programming with linear fractional functionals. *Naval Research Logistics Quarterly* **9**, 181-186 (1962). [DOI: 10.1002/nav.3800090303](https://doi.org/10.1002/nav.3800090303)
13. de Moura, L. & Bjørner, N. Z3: An Efficient SMT Solver. In *TACAS 2008*, LNCS 4963, 337-340 (Springer, 2008). [DOI: 10.1007/978-3-540-78800-3_24](https://doi.org/10.1007/978-3-540-78800-3_24)
14. de Moura, L. & Ullrich, S. The Lean 4 Theorem Prover and Programming Language. In *CADE 28*, LNCS 12699, 625-635 (Springer, 2021). [DOI: 10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37)
15. Aduru, K. Chemistry-resolved disagreement between Materials Project-compatible PBE(+U) and r2SCAN stability verdicts in the GNoME materials database. *arXiv:2610.33101* (2026). [https://arxiv.org/abs/2610.33101](https://arxiv.org/abs/2610.33101)
