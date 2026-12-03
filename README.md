# Exact Canonical Partition Function and Helmholtz vs. Casimir Forces in the $`d \ge 2`$ Spherical Model (`ORB-PHYS-56`)

[![Verify Lean 4](https://github.com/sntntHb/spherical-helmholtz-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/spherical-helmholtz-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24726687.svg)](https://doi.org/10.5281/zenodo.24726687)
[![Concept DOI](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.24726686-blue)](https://doi.org/10.5281/zenodo.24726686)
[![Unsolved Science PR](https://img.shields.io/badge/Unsolved%20Science-PR%20%233581%20(CI%203%2F3%20PASS)-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/3581)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-56** inside OpenProblemBench (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)) beyond one dimension and beyond the free Gaussian fixed point, delivering the complete exact fixed-magnetization (canonical) theory of the $`d \ge 2`$ **short-range Berlin–Kac spherical model** across finite hypercubic tori and 3D film geometries (`PBC`, `ABC`, `DBC`, `NN`).

- **Version DOI (v1.0.0):** [`10.5281/zenodo.24726687`](https://doi.org/10.5281/zenodo.24726687)
- **Concept DOI (All versions):** [`10.5281/zenodo.24726686`](https://doi.org/10.5281/zenodo.24726686)
- **Unsolved Science PR:** [Okidoki9903/unsolved-science#3581](https://github.com/Okidoki9903/unsolved-science/pull/3581) (CI 3/3 PASS)

---

## Summary of Main Results & Formalized Theorems

1. **Exact Fixed-$`M`$ Partition Function (Deliverable 1):**
   - Orthogonal separation of the zero mode $`\mathbf{e}_0 = N^{-1/2}\mathbf{1}`$ reduces $`(\sum s_i = M, \sum s_i^2 = N)`$ identically to an $`(N-1)`$-sphere of radius $`R_m = \sqrt{N(1-m^2)}`$ ($`m = M/N`$), with exact coupling rescaling $`K_{\mathrm{eff}} = K(1-m^2)`$ for constant-degree BCs (`PBC`, `NN`).
   - Universal Schur-complement Bromwich contour representation valid for all $`N \ge 2`$, $`|M| < N`$, $`K \in \mathbb{R}`$, and all BCs (`PBC`, `ABC`, `DBC`, `NN`), with closed-form resolvent $`G_0(z)`$, closed form at $`K=0`$, saturated limit $`|M| \to N^-`$, and exact $`N=2,3,4`$ benchmarks ($`\mathrm{erf}`$ at $`2\times 2`$).
2. **Helmholtz Free Energy, Both Force Conventions & Non-Scaling Corrections (Deliverable 2):**
   - Exact finite-$`N`$ non-scaling $`\frac{\ln N}{N}`$ corrections across all three regimes on $`d>2`$ PBC tori: $`+\frac{1}{2}`$ ($`K_{\mathrm{eff}} < K_c`$), $`+\frac{2}{d}`$ ($`K_{\mathrm{eff}} = K_c, 2<d<4`$), and $`-(g_{\min}/2 - 1)`$ ($`K_{\mathrm{eff}} > K_c`$).
   - Exact 3D film ($`\infty^2 \times L`$) force difference $`F_{\mathrm{H}}^{(M)} - F_{\mathrm{H}}^{(m)} = m(h_{\mathrm{CE}} - h_{\mathrm{bulk}})`$, exact PBC scaling amplitude $`-\frac{2\zeta(3)}{5\pi}`$, exact ABC amplitude $`\frac{1}{3}\mathrm{Cl}_2(\frac{\pi}{3}) - \frac{\zeta(3)}{6\pi}`$, strictly attractive fixed-$`m`$ force $`\Theta_{\mathrm{H}}^{(m,\mathrm{PBC})} < 0`$, and exact sign reversal of the fixed-$`M`$ force to repulsive at $`x_m^* = 1.6753624296\dots`$ ($`K = K_c`$).
3. **Ensemble Comparison with Grand-Canonical Casimir Force (Deliverable 3):**
   - Exact bilateral Laplace & Legendre relations, universal inequality $`f_{\mathrm{ex}}^{\mathrm{CE}} \ge f_{\mathrm{ex}}^{\mathrm{GCE}}`$, and full classification separating $`m=0`$ / coexistence-dome coincidence from genuine $`O(L^{-3})`$, $`O(m^2/L^2)`$, and $`\frac{\ln N}{N}`$ divergences.

In [`SphericalHelmholtz.lean`](SphericalHelmholtz.lean) (1,160 lines, **272 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Lean Symbol | Mathematical Role |
|---|---|
| `zero_mode_dev_sum`, `cleared_spherical_pythagoras`, `cleared_spherical_radius_reduction` | Orthogonal zero-mode separation & radius reduction $`\sum \delta_i^2 = N(1-m^2)`$ |
| `lagrange_double_sum_identity`, `cauchy_schwarz_bound`, `saturation_all_equal` | Cauchy–Schwarz bound $`M^2 \le N \sum s_i^2`$ & saturation characterization |
| `quadratic_form_decomposition`, `orthogonal_coupling_rescale`, `schur_complement_exponent` | Exact energy shift $`KdM^2/N`$, $`K_{\mathrm{eff}}=K(1-m^2)`$, & Schur-complement exponent |
| `discrete_helmholtz_M_vs_m_diff`, `smooth_helmholtz_M_vs_m_diff` | Exact discrete & continuous fixed-$`M`$ vs. fixed-$`m`$ force identity |
| `scaling_3d_pbc_force_diff`, `scaling_3d_pbc_fixedm_attractive`, `scaling_3d_pbc_fixedM_repulsive` | 3D PBC scaling force difference & sign-reversal threshold |
| `canonical_ge_grand_canonical_excess`, `canonical_strict_separation`, `ratQ_cauchy_schwarz` | Legendre ensemble inequality & explicit non-vacuity rational witness `RatQ` |

---

## Repository Contents

- [`SphericalHelmholtz.lean`](SphericalHelmholtz.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (`exit 0`, 5/5 suites pass).
- [`paper/spherical_helmholtz.tex`](paper/spherical_helmholtz.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean SphericalHelmholtz.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
