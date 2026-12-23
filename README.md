# Qudit Depolarizing Quantum Capacity: Breaking the $c = 1$ Barrier and the Three-Use Wall

Lean 4–verified three- and four-use witnesses for the $d$-dimensional depolarizing channel
$\mathcal{D}_q^{(d)}(\sigma) = (1 - q)\sigma + \frac{q}{d}I_d$, conditional on Dave Goel's universal quadratic criterion (`hexagon:2612.01781v1` / v4 [`doi:10.5281/zenodo.25550554`](https://doi.org/10.5281/zenodo.25550554) / v3 [`doi:10.5281/zenodo.25451464`](https://doi.org/10.5281/zenodo.25451464), Concept [`doi:10.5281/zenodo.25162752`](https://doi.org/10.5281/zenodo.25162752), Eqs. (1)–(2)):

- **All-$d \ge 2$ barrier breaking below $c = 1$ (`QuditDepolFull.lean`):** The single fixed integer-coordinate 3-qudit witness
  $$|\phi_0\rangle = \frac{7|D_1^3\rangle + 2|D_3^3\rangle}{\sqrt{53}}, \qquad |\phi_1\rangle = \frac{|D_0^3\rangle - |D_2^3\rangle}{\sqrt{2}}$$
  certifies $q_{\mathrm{th}}(d) > \frac{1}{2} - \frac{19823}{20000\,d} = \frac{1}{2} - \frac{0.99115}{d}$ for **every** integer $d \ge 2$ ($>3.026\times$ tighter than Erno Pirinen's Dec 2026 unconditional bound $c = 3$, and breaking the bosonic-limit ceiling $c = 1$).
- **Strict 3-use vs. 1-use separation for ALL integers $d \ge 2$ (`QuditDepolBeatQ1Small.lean`, `QuditDepolBeatQ1Tail.lean`):** $q_3(d) > q_1(d) \equiv q_{\mathrm{AD}}^{\mathrm{method}}(d)$ (Pirinen's exact single-use bosonic-limit antidegradability ceiling, Theorem 4(2) Eq. (14)) for every $d \ge 2$, via 14 exact rational certificates for $d \in \{2,\dots,15\}$ (including the razor-thin pinch point at $d = 7$, where $q_3(7) - q_1(7) \approx +6.98\times 10^{-8}$) plus the `[2/2]` Padé rational upper bound $q_{22}(d) = \frac{5d^3 + 32d^2 - 12d + 32}{10d^3 + 84d^2 + 64d} > q_1(d)$ at fixed $(t,s)=(2/7,-1)$ for all $d \ge 16$.
- **Breaking the 3-use wall at $k = 4$ for $d \in \{5, 6, 7, 8\}$ (`QuditDepolK4.lean`):** Addressing the qudit analogue of Goel's qubit Open Question 9.1 via two non-symmetric 4-qudit phases certified directly against Eq. (1) with zero square roots (surpassing the optimized symmetric $k=3$ threshold and all unconstrained $k=3$ witnesses found in our numerical searches):
  - **Phase I (real integer singlet-dressed mixed-parity state, $d = 5, 6, 7$):** Lean-certified at $q = 23649/62500 = 0.378384$ ($d=5$, $1.03\times$ wider margin over $q_1$), $q = 196201/500000 = 0.392402$ ($d=6$, $1.90\times$), and $q = 40341/100000 = 0.403410$ ($d=7$, **$98.1\times$** wider margin over $q_1(7)$ than symmetric $k=3$, and **$9.64\times$** wider than unconstrained $\mathbb{C}^8$ $k=3$).
  - **Phase II (genuinely complex $\mathbb{Z}[i]$ $\mathrm{GHZ}_4$-anchored state, $d = 8$):** Lean-certified at $q = 103079/250000 = 0.412316$ ($2.09\times$ wider margin over $q_1(8)$), where real-only states in the same subspace fail ($S_A - 1 = -1.470\times 10^{-5} < 0$).
- **Qutrit ($d = 3$) Lean certificate (`QuditDepolQutrit.lean`) & 60-digit table:** End-to-end Lean-verified certificate at $q = 3341717/10000000 = 0.3341717$ ($p \approx 0.2970415111$), beating $q_1(3) = 1/3$ and Pirinen's unconditional $0.31500$, plus a 60-digit optimized 3-qudit table $q_3(d)$ for $2 \le d \le 1000$ approaching $c_3(\infty) \approx 0.99113135$.

> **Dependency note:** Positive quantum capacity ($Q(\mathcal{D}_q^{(d)}) > 0$) relies on Dave Goel's unrefereed Dec 2026 preprint [`hexagon:2612.01781v1`](https://hexagonmath.org/abs/2612.01781v1) / v4 [`doi:10.5281/zenodo.25550554`](https://doi.org/10.5281/zenodo.25550554) (v3 [`25451464`](https://doi.org/10.5281/zenodo.25451464), Concept [`25162752`](https://doi.org/10.5281/zenodo.25162752)). Everything downstream of Goel's criterion—from constructing $\rho_0, M$ out of $\mathcal{D}_q^{(d)}$ through checking every Sylvester equation, direct Eq. (1) trace, and strict positivity proof—is kernel-verified across seven standalone pure Lean 4 (`v4.33.1`) files with **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, and **zero `set_option` overrides**.
>
> **Archival DOI (Zenodo, v1.2.1):** https://doi.org/10.5281/zenodo.25541256 (Concept DOI: https://doi.org/10.5281/zenodo.25509514)  
> **Contact:** BrightBurrow Labs (https://brightburrowlabs.com, `research@brightburrowlabs.com`)

## Quick Verification

Requires Lean 4 `v4.33.1` (e.g., via `elan`):

```bash
./verify.sh
```

Or run each standalone file directly:

```bash
elan run leanprover/lean4:v4.33.1 lean lean/QuditDepolFull.lean
elan run leanprover/lean4:v4.33.1 lean lean/QuditDepolBeatQ1Small.lean
elan run leanprover/lean4:v4.33.1 lean lean/QuditDepolBeatQ1Tail.lean
elan run leanprover/lean4:v4.33.1 lean lean/QuditDepolK4.lean
elan run leanprover/lean4:v4.33.1 lean lean/QuditDepolQutrit.lean
elan run leanprover/lean4:v4.33.1 lean lean/QuditDepolCore.lean
elan run leanprover/lean4:v4.33.1 lean lean/QuditDepolAllD.lean
```

## Repository Layout

```
.
├── paper/
│   ├── main.tex               # Preprint source (12 pages)
│   ├── refs.bib               # Verified BibTeX citations
│   └── main.pdf               # Compiled PDF (tectonic)
├── lean/
│   ├── QuditDepolFull.lean        # End-to-end all-d >= 2 proof at c = 0.99115 (raw D_q^(d) -> Sylvester -> P/Q > 0)
│   ├── QuditDepolBeatQ1Small.lean # End-to-end d = 2..15 certificates proving q_3(d) > q^+(d) > q_1(d) (incl. d = 7)
│   ├── QuditDepolBeatQ1Tail.lean  # End-to-end all-d >= 16 proof via [2/2] Padé bound q_22(d) > q_1(d)
│   ├── QuditDepolK4.lean          # End-to-end d = 5..8 4-use direct Eq. (1) certificates beating symmetric & searched k = 3 witnesses
│   ├── QuditDepolQutrit.lean      # End-to-end d = 3 qutrit certificate (q = 3341717/10000000)
│   ├── QuditDepolCore.lean        # 1-use formula, S_0 ≡ 1 identity, c* < 0.99115, AM-HM core of Goel's PPT bound
│   └── QuditDepolAllD.lean        # Standalone P(u+2), Q(u+2) positivity proof
├── scripts/
│   ├── gen_full_lean.py           # Generates exact ZZ[d][√3] Sylvester certificates (c = 0.99115)
│   ├── gen_beat_q1_lean.py        # Generates QuditDepolBeatQ1Small.lean & QuditDepolBeatQ1Tail.lean
│   ├── gen_k4_lean.py             # Generates QuditDepolK4.lean (Phase I ZZ & Phase II Z[i] direct Eq. (1) proofs)
│   ├── exact_k_hunt.py            # Singularity-free float64 envelope-theorem gradient engine (full d^k & 2-level)
│   ├── m1_deep_break_k3.py        # Exact multi-core sweeps across qubits k=4..7, qutrits C^81/C^243, d=5..10, d->inf
│   ├── fast_all_d_poly.py         # Exact ZZ[d] Cramer's rule builder for P(d)/Q(d)
│   ├── opt_and_plot.py            # 60-digit mpmath optimizer for q_3(d)
│   ├── hunt_SA.py                 # Exact CPU evaluator & L-BFGS optimizer
│   └── sym_depol.py               # Exact Schur–Weyl Sym^k depolarizing channel
├── data/
│   ├── poly_c992.py               # Exact integer polynomial coefficients at c = 124/125
│   ├── poly_c9915.py              # Exact integer polynomial coefficients at c = 1983/2000
│   └── qutrit_k3_record.npz       # Saved qutrit k=3 L-BFGS state
├── figures/
│   └── qudit_depol_bounds.png     # Main two-panel threshold figure
├── verify.sh                      # Runs Lean 4 verification + #print axioms audit across all 7 files
└── SHA256SUMS.txt                 # Integrity checksums
```

## Main Lean 4 Audit Summary

| File | Key Theorems | Axioms |
|---|---|---|
| `QuditDepolFull.lean` | `end_to_end_SA_gt_one_all_d` | `[propext, Quot.sound]` |
| `QuditDepolFull.lean` | `build_rho0..2_eq`, `sylvester0..2_ok`, `M3_is_zero`, `total_SA_eq_PQ` | `[propext]` |
| `QuditDepolBeatQ1Small.lean` | `D2..D15.{q_gt_q1, params_valid, SA_gt_one}` (42 thms) | none |
| `QuditDepolBeatQ1Small.lean` | `D2..D15.{build_ok, sylv_ok, trace_ok}` (42 thms) | `[propext]` |
| `QuditDepolBeatQ1Tail.lean` | `q22_in_interval_and_gt_q1`, `total_SA_eq_PQ_eval`, `beats_q1_for_ge_16` | `[propext, Quot.sound]` |
| `QuditDepolBeatQ1Tail.lean` | `depol_params_valid`, `build_rho/M0..2_eq`, `sylvester0..2_ok`, `trace0..2_eq`, `M3_is_zero` | `[propext]` |
| `QuditDepolK4.lean` | `D5..D8.{params_valid, orth_ok, eq1_violation}` (12 thms) | none |
| `QuditDepolK4.lean` | `D5..D8.mask0_ok..mask14_ok` (60 thms) | `[propext]` |
| `QuditDepolQutrit.lean` | `qutrit_params_valid`, `qutrit_beats_q1` | none |
| `QuditDepolQutrit.lean` | `build_rho0..2_eq`, `sylvester0..2_ok`, `M3_is_zero` | `[propext]` |
| `QuditDepolCore.lean` | `one_use_*`, `S0_universal_identity`, `ppt_obstruction` | `[propext, Quot.sound]` |
| `QuditDepolCore.lean` | `witness_2_7_cstar_lt_99115`, `S1_99115_pos` | none |
| `QuditDepolAllD.lean` | `all_d_witness_c99115` | `[propext, Quot.sound]` |

## Building the Paper

```bash
cd paper && tectonic main.tex
```

## AI Use Disclosure

Autonomous AI systems assisted in literature review, symbolic/numerical computation, Lean 4 formalization, and writing. Every claim downstream of Goel's criterion is kernel-verified in Lean 4 (`v4.33.1`). BrightBurrow Labs (https://brightburrowlabs.com) oversees and assumes responsibility for this release.

## License

Dual-licensed (see [`LICENSE`](LICENSE)): **MIT** for code, Lean 4 proofs, scripts, and data (`lean/`, `scripts/`, `data/`, `verify.sh`), and **CC BY 4.0** for the manuscript, documentation, and figures (`paper/`, `figures/`, `README.md`).
