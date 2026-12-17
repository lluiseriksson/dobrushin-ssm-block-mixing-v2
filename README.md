# Dobrushin Uniqueness, Strong Spatial Mixing, Overlapping Block-Dynamics Spectral-Gap and Entropy-Factorization Induction, and Sharp Obstructions to Complete Analyticity

**AIRR.SCIENCE Record:** `ARR-2026-7APPCT8GM198ERNP` (Version 2)  
**Canonical URL:** https://airr.science/papers/ARR-2026-7APPCT8GM198ERNP/  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Code & Data License:** MIT (`LICENSE`, `LICENSES.json`) | **Manuscript License:** CC-BY-4.0 (`LICENSES/MANUSCRIPT.md`)

## Scope & Explicit Retraction of Version 1 Overclaims

This repository contains the complete, self-contained, formally verified Version 2 reconstruction of AIRR.SCIENCE Record `ARR-2026-7APPCT8GM198ERNP`. All unproved four-dimensional continuum $SU(N)$ Yang–Mills claims, unconditional weak-coupling complete analyticity (`(H-CA)` at arbitrary $g_0 \le g_*$), unconditional weak-coupling log-Sobolev / Osterwalder–Seiler mass-gap claims, and all-volume thermodynamic-limit imports from Version 1 are **explicitly retracted and adjudicated** in Section 1 and Table 1 of `paper.pdf`.

In their place, Version 2 establishes from first principles an unconditional, transcendental-free, machine-checked theory of:

1. **Pillar 1 — Exact Dobrushin Interdependence, Weighted Decay & Cauchy Thermodynamic Limits** (`lean/DobrushinCore.lean` [15 theorems], `lean/SpatialMixingThermodynamicLimit.lean` [14 theorems]):
   - Finite-volume Dobrushin $\ell_\infty$ and dual $\ell_1$ contraction, Neumann Green's matrix $D = (I - C)^{-1}$ row-sum bound $\le (1 - \alpha_{\mathrm{Dob}})^{-1}$ and uniqueness, TV–oscillation, site-by-site telescoping path coupling, and Gibbs-sampler fixed-point derivation of Dobrushin's comparison inequality;
   - Weighted Dobrushin exponential decay $D_{ij} \le \frac{1}{(1 - \alpha_r) r^{\mathrm{dist}(i,j)}}$, finite-range Dobrushin-to-SSM amplification, sub-volume pinning stability (Weighted Dobrushin $\implies$ Strong Spatial Mixing), explicit Cauchy thermodynamic-limit rate $\frac{M}{(1 - \alpha_r) r^{R_n}}$ with Archimedean boundary uniqueness over $\mathbb{Q}$, connected-covariance decay, and exact rational 4-site chain Green's matrix certificate ($D_{0,3} = 3/55$).
2. **Pillar 2 — Exact SSM-to-Block Bridge & Martinelli–Olivieri / Cesi Two-Block Spectral-Gap & Entropy Induction** (`lean/BlockDynamicsSpectralGap.lean` [16 theorems]):
   - Direct SSM-to-block-contraction bridge proving $|K(x,y) - \mu(y)| \le \varepsilon \mu(y) \implies \|K v\|_\mu^2 \le \varepsilon^2 \|v\|_\mu^2$ on $L_0^2(\mu)$, feeding directly into orthogonal-projection Bessel-angle bound $\|\Pi_A f\|^2 + \|\Pi_B f\|^2 \le (1 + \varepsilon)\|f\|^2$ (for constant-fixing conditional expectations $\Pi_B \mathbf{1} = \mathbf{1}$) and exact two-block variance factorization $\mathrm{Var}_\mu(f) \le \frac{1}{1-\varepsilon}(\mu[\mathrm{Var}_A(f)] + \mu[\mathrm{Var}_B(f)])$ giving $\lambda_{\mathrm{block}} \ge (1 - \varepsilon)\min(\lambda_A, \lambda_B)$;
   - Exact sharpness on the 2-site Ising model for every $\varepsilon \in [0, 1)$ (exact $\varepsilon^2$ eigenvector $\sigma_2$, exact ratio-mixing constant $\varepsilon$), two-block entropy quasi-factorization, Cesi mixing ratio $C_{\mathrm{mix}}(\varepsilon) = \frac{1+\varepsilon}{1-\varepsilon}$, Weierstrass product lower bound, volume-uniform multi-scale LSI/spectral-gap induction $\rho_m \ge \left(1 - \frac{2\varepsilon_0}{1 - q}\right)\rho_0 > 0$, doubling-scale dominance, and density-ratio perturbation ratio $C_{\mathrm{mix}}(\varepsilon)$.
3. **Pillar 3 — Three Sharp Obstructions to Complete Analyticity** (`lean/CompleteAnalyticityObstructions.lean` [14 theorems]):
   - **(A) Critical Dobrushin Breakdown & Bethe-Tree Phase Coexistence:** exact degree-parity thresholds ($\alpha_{\mathrm{Dob}}^{\Delta=2}(t) = \frac{2t}{1+t^2} < 1$, $\alpha_{\mathrm{Dob}}^{\Delta=3}(t) = 3t$ crossing $1$ at $t_c^{\mathrm{Dob}} = 1/3$, $\alpha_{\mathrm{Dob}}^{\Delta=4}(t) = \frac{4t}{1+t^2}$), and exact supercritical binary Bethe-tree rational witness $t = 5/8, m_* = 4/5$ with uniform boundary sensitivity $\mathrm{TV}_L \ge 4/5$ for all $L \in \mathbb{N}$;
   - **(B) Exact WSM vs. SSM Separation:** on the decorated binary tree $T_L^{\mathrm{ext}}$ at $t = 5/8$ ($u = 80/89$), the unpinned model obeys exponential Weak Spatial Mixing $|m_L^+ - m_L^-| \le 4^{-(L-1)}$ (exact Lipschitz constant $7605/31684 < 1/4$) while pinning the partner leaves to $-1$ freezes boundary sensitivity at $\mathrm{TV}_L^{\mathrm{pin}} \ge 4/5$ for all $L$;
   - **(C) Gauge-Holonomy & Non-Compact Interface Obstructions:** exact $\mathbb{Z}_2$ $L$-plaquette ladder holonomy conservation, closed-form plaquette shift $\frac{2 t^{L-1}(1-t^2)}{1 - t^{2L}}$, weak-coupling scaling-window $O(1)$ midpoint rung jump $\ge 4/5$ at $t_M = 1 - \frac{1}{2M}$ for all $M \ge 1$, and non-compact discrete harmonic midpoint plateau $1/2$ independent of $M$.
4. **V1 Adjudication & Chained Master Synthesis** (`lean/V1AdjudicationAndSynthesis.lean` [12 theorems]):
   - 4D binomial generating-function shell bound $(1-q)^4 \sum_{r=0}^N \binom{r+3}{3} q^r \le 1$, Cesi double-exponential tail convergence, finite-window exhaustion, v1 Remark 5.2 pointwise variance failure ($7/64 < 1/4$), v1 Remark 6.3 $1/N_t$ time-average obstruction, Archimedean transfer-operator clustering-to-gap theorem over $\mathbb{Q}$, `SU(N)` Ricci ratio $N/4$ audit, genuinely chained Master Pipeline Theorem, and Master Obstruction Trichotomy.

## Independent Verification

### 1. Lean 4.36.0 (Standalone, Zero Mathlib, `-DwarningAsError=true`)
```bash
lake build
lake env lean lean/AuditAxioms.lean
```
All **71 headline theorems** compile with zero warnings, `0 sorry`, `0 admit`, `0 native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.

### 2. AST-Audited Zero-Float Exact Python / SymPy Suite
```bash
python3 src/verify_zero_float.py
pytest -v -W error tests/
```
All **5 exact suites** and **7/7 pytest tests** pass with `0` float literals, `0` `float()` casts, and `0` warnings. Exact rational certificates are exported to `data/verification_summary.json`.

### 3. Reproducing Figures and Manuscript
```bash
python3 scripts/generate_figures.py
pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex
```
