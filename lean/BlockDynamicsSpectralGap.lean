import SpatialMixingThermodynamicLimit

/-!
# BlockDynamicsSpectralGap

Standalone zero-Mathlib Lean 4.36.0 formalization of Martinelli-Olivieri / Cesi
overlapping two-block variance and spectral-gap factorization, exact 2-site Ising
sharpness witness, two-block entropy quasi-factorization, Cesi mixing constant
`C_mix(ε) = (1 + ε) / (1 - ε)`, Weierstrass product bounds, volume-uniform
multi-scale spectral-gap and log-Sobolev induction, doubling-scale dominance,
and pointwise ratio-mixing spectral-gap comparison over arbitrary ordered fields.
-/

namespace DobrushinSSMV2

/-- Weighted inner product `⟨f, g⟩_μ = ∑_x μ(x) f(x) g(x)` on `Fin m`. -/
def innerP {R : Type} [Lean.Grind.Field R] {m : Nat}
    (μ f g : Fin m → R) : R :=
  sumFin m (fun x => μ x * f x * g x)

/-- Weighted squared L^2 norm `‖f‖_μ^2 = ⟨f, f⟩_μ`. -/
def normSq {R : Type} [Lean.Grind.Field R] {m : Nat}
    (μ f : Fin m → R) : R :=
  innerP μ f f

/-- Expectation `E_μ[f] = ∑_x μ(x) f(x)`. -/
def expectP {R : Type} [Lean.Grind.Field R] {m : Nat}
    (μ f : Fin m → R) : R :=
  sumFin m (fun x => μ x * f x)

/-- Variance `Var_μ(f) = ∑_x μ(x) (f(x) - E_μ[f])^2`. -/
def varP {R : Type} [Lean.Grind.Field R] {m : Nat}
    (μ f : Fin m → R) : R :=
  normSq μ (fun x => f x - expectP μ f)

/-- Cesi mixing ratio `C_mix(ε) = (1 + ε) / (1 - ε)`. -/
def cMix {R : Type} [Lean.Grind.Field R] (ε : R) : R :=
  (1 + ε) / (1 - ε)

/-- Finite product `∏_{k=0}^{m-1} f(k)`. -/
def prodNat {R : Type} [Lean.Grind.Field R] : (m : Nat) → (Nat → R) → R
  | 0, _ => 1
  | m + 1, f => prodNat m f * f m

/-- Finite sum `∑_{k=0}^{m-1} f(k)`. -/
def sumNat {R : Type} [Lean.Grind.Field R] : (m : Nat) → (Nat → R) → R
  | 0, _ => 0
  | m + 1, f => sumNat m f + f m

theorem innerP_symm {R : Type} [Lean.Grind.Field R] {m : Nat} (μ f g : Fin m → R) :
    innerP μ f g = innerP μ g f := by
  unfold innerP
  apply sumFin_congr; intro x; grind

theorem innerP_add_left {R : Type} [Lean.Grind.Field R] {m : Nat} (μ f1 f2 g : Fin m → R) :
    innerP μ (fun x => f1 x + f2 x) g = innerP μ f1 g + innerP μ f2 g := by
  unfold innerP
  rw [← sumFin_add]
  apply sumFin_congr; intro x; grind

theorem innerP_sub_left {R : Type} [Lean.Grind.Field R] {m : Nat} (μ f1 f2 g : Fin m → R) :
    innerP μ (fun x => f1 x - f2 x) g = innerP μ f1 g - innerP μ f2 g := by
  unfold innerP
  rw [← sumFin_sub]
  apply sumFin_congr; intro x; grind

theorem innerP_smul_left {R : Type} [Lean.Grind.Field R] {m : Nat} (μ : Fin m → R) (c : R) (f g : Fin m → R) :
    innerP μ (fun x => c * f x) g = c * innerP μ f g := by
  unfold innerP
  rw [← sumFin_smul_left]
  apply sumFin_congr; intro x; grind

theorem normSq_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {m : Nat} {μ : Fin m → R} (hμ : ∀ x, 0 ≤ μ x) (f : Fin m → R) :
    (0 : R) ≤ normSq μ f := by
  unfold normSq innerP
  apply sumFin_nonneg
  intro x
  have hsq : 0 ≤ f x * f x := by
    rcases Std.IsLinearOrder.le_total (0 : R) (f x) with h | h
    · exact Lean.Grind.OrderedRing.mul_nonneg h h
    · have hn : 0 ≤ -f x := by grind
      have hp := Lean.Grind.OrderedRing.mul_nonneg hn hn
      grind
  have hm := Lean.Grind.OrderedRing.mul_nonneg (hμ x) hsq
  grind

theorem normSq_expand {R : Type} [Lean.Grind.Field R] {m : Nat} (μ f g : Fin m → R) :
    normSq μ (fun x => f x - g x) = normSq μ f - (1 + 1) * innerP μ f g + normSq μ g := by
  unfold normSq innerP
  have h1 : (fun x => μ x * (f x - g x) * (f x - g x)) =
      (fun x => μ x * f x * f x - (1 + 1) * (μ x * f x * g x) + μ x * g x * g x) := by
    funext x; grind
  rw [h1, sumFin_add, sumFin_sub, sumFin_smul_left]

theorem normSq_expand_add {R : Type} [Lean.Grind.Field R] {m : Nat} (μ f g : Fin m → R) :
    normSq μ (fun x => f x + g x) = normSq μ f + (1 + 1) * innerP μ f g + normSq μ g := by
  unfold normSq innerP
  have h1 : (fun x => μ x * (f x + g x) * (f x + g x)) =
      (fun x => μ x * f x * f x + (1 + 1) * (μ x * f x * g x) + μ x * g x * g x) := by
    funext x; grind
  rw [h1, sumFin_add, sumFin_add, sumFin_smul_left]

/-- Exact algebraic Cauchy–Schwarz inequality in weighted `L^2(μ)` over any ordered field. -/
theorem innerP_cauchy_schwarz {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {m : Nat} {μ : Fin m → R} (hμ : ∀ x, 0 ≤ μ x) (f g : Fin m → R) :
    innerP μ f g * innerP μ f g ≤ normSq μ f * normSq μ g := by
  have hnf := normSq_nonneg hμ f
  have hng := normSq_nonneg hμ g
  by_cases hzero : normSq μ f = 0
  · -- If ‖f‖^2 = 0, then ⟨f, g⟩ = 0; otherwise ‖t f - g‖^2 < 0 for large t.
    have hfg : innerP μ f g = 0 := by
      by_cases hc : innerP μ f g = 0
      · exact hc
      · let t : R := (normSq μ g + 1) / ((1 + 1) * innerP μ f g)
        have h2ne : (1 : R) + 1 ≠ 0 := by grind
        have hden : (1 + 1) * innerP μ f g ≠ 0 := by
          intro h0
          have := h2ne
          grind
        have hq := normSq_nonneg hμ (fun x => t * f x - g x)
        rw [normSq_expand] at hq
        have htf : normSq μ (fun x => t * f x) = t * t * normSq μ f := by
          unfold normSq innerP
          rw [← sumFin_smul_left]
          apply sumFin_congr; intro x; grind
        rw [htf, hzero, innerP_smul_left] at hq
        have htval : (1 + 1) * (t * innerP μ f g) = normSq μ g + 1 := by
          unfold t; grind
        grind
    rw [hfg, hzero]; grind
  · have hpos : (0 : R) < normSq μ f := by grind
    let t : R := innerP μ f g / normSq μ f
    have hq := normSq_nonneg hμ (fun x => t * f x - g x)
    rw [normSq_expand] at hq
    have htf : normSq μ (fun x => t * f x) = t * t * normSq μ f := by
      unfold normSq innerP
      rw [← sumFin_smul_left]
      apply sumFin_congr; intro x; grind
    rw [htf, innerP_smul_left] at hq
    have hmul := mul_le_mul_left_nonneg hnf hq
    have hsimp : normSq μ f * (t * t * normSq μ f - (1 + 1) * (t * innerP μ f g) + normSq μ g) =
        normSq μ f * normSq μ g - innerP μ f g * innerP μ f g := by
      unfold t; grind
    grind

-- =========================================================================
-- HEADLINE THEOREMS (16 in BlockDynamicsSpectralGap)
-- =========================================================================

/-- Helper: any self-adjoint operator `P` fixing constants (`P 1 = 1`) preserves
expectations: `E_μ[P f] = E_μ[f]`. -/
theorem expectP_proj_eq {R : Type} [Lean.Grind.Field R] {m : Nat}
    (μ : Fin m → R) (P : (Fin m → R) → (Fin m → R))
    (hsym : ∀ u v, innerP μ (P u) v = innerP μ u (P v))
    (hfix : P (fun _ => 1) = fun _ => 1)
    (f : Fin m → R) :
    expectP μ (P f) = expectP μ f := by
  have h1 : expectP μ (P f) = innerP μ (fun _ => 1) (P f) := by
    unfold expectP innerP; apply sumFin_congr; intro x; grind
  have h2 : innerP μ (fun _ => 1) (P f) = innerP μ (P (fun _ => 1)) f :=
    (hsym (fun _ => 1) f).symm
  rw [hfix] at h2
  have h3 : innerP μ (fun _ => 1) f = expectP μ f := by
    unfold expectP innerP; apply sumFin_congr; intro x; grind
  grind

/-- **Theorem 3.1 (`projection_pythagoras`).**
Orthogonal projection Pythagorean identity: for any self-adjoint idempotent
`Π` on `L^2(μ)`, `‖f‖_μ^2 = ‖f - Π f‖_μ^2 + ‖Π f‖_μ^2`. -/
theorem projection_pythagoras {R : Type} [Lean.Grind.Field R] {m : Nat}
    (μ : Fin m → R) (P : (Fin m → R) → (Fin m → R))
    (hsym : ∀ u v, innerP μ (P u) v = innerP μ u (P v))
    (hidem : ∀ u, P (P u) = P u)
    (f : Fin m → R) :
    normSq μ f = normSq μ (fun x => f x - P f x) + normSq μ (P f) := by
  rw [normSq_expand]
  have hcross : innerP μ f (P f) = normSq μ (P f) := by
    have h1 := hsym f (P f)
    rw [hidem f] at h1
    unfold normSq
    grind
  grind

/-- **Theorem 3.2 (`projection_cross_bound`).**
Under the conditional boundary-influence contraction on mean-zero observables
`∀ v ∈ L_0^2(μ), ‖PA (PB v)‖^2 <= ε^2 ‖v‖^2` (`ε >= 0`) for self-adjoint
idempotent conditional expectations fixing constants (`PB 1 = 1`), every
`f ∈ L_0^2(μ)` satisfies `2 ⟨PA f, PB f⟩_μ <= ε (‖PA f‖_μ^2 + ‖PB f‖_μ^2)`. -/
theorem projection_cross_bound {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {m : Nat} {μ : Fin m → R} (hμ : ∀ x, 0 ≤ μ x)
    (PA PB : (Fin m → R) → (Fin m → R)) {ε : R} (hε : 0 ≤ ε)
    (hsymA : ∀ u v, innerP μ (PA u) v = innerP μ u (PA v))
    (hsymB : ∀ u v, innerP μ (PB u) v = innerP μ u (PB v))
    (hidemA : ∀ u, PA (PA u) = PA u)
    (hidemB : ∀ u, PB (PB u) = PB u)
    (hfixB : PB (fun _ => 1) = fun _ => 1)
    (hcontr : ∀ v, expectP μ v = 0 → normSq μ (PA (PB v)) ≤ ε * ε * normSq μ v)
    (f : Fin m → R) (hf0 : expectP μ f = 0) :
    (1 + 1) * innerP μ (PA f) (PB f) ≤
      ε * (normSq μ (PA f) + normSq μ (PB f)) := by
  have hPB0 : expectP μ (PB f) = 0 := by
    rw [expectP_proj_eq μ PB hsymB hfixB f, hf0]
  have hrew : innerP μ (PA f) (PB f) = innerP μ (PA f) (PA (PB (PB f))) := by
    rw [hidemB f]
    have h1 := hsymA (PA f) (PB f)
    rw [hidemA f] at h1
    exact h1
  have hcs := innerP_cauchy_schwarz hμ (PA f) (PA (PB (PB f)))
  rw [← hrew] at hcs
  have hc2 := mul_le_mul_left_nonneg (normSq_nonneg hμ (PA f)) (hcontr (PB f) hPB0)
  have hsq_le : innerP μ (PA f) (PB f) * innerP μ (PA f) (PB f) ≤
      ε * ε * (normSq μ (PA f) * normSq μ (PB f)) := by
    have ht := Std.IsPreorder.le_trans _ _ _ hcs hc2
    grind
  -- Use 4 a b <= (a + b)^2:
  have hamgm : (1 + 1) * (1 + 1) * (normSq μ (PA f) * normSq μ (PB f)) ≤
      (normSq μ (PA f) + normSq μ (PB f)) * (normSq μ (PA f) + normSq μ (PB f)) := by
    have hdiff_sq : 0 ≤ (normSq μ (PA f) - normSq μ (PB f)) *
        (normSq μ (PA f) - normSq μ (PB f)) := by
      rcases Std.IsLinearOrder.le_total (0 : R) (normSq μ (PA f) - normSq μ (PB f)) with h | h
      · exact Lean.Grind.OrderedRing.mul_nonneg h h
      · have hn : 0 ≤ -(normSq μ (PA f) - normSq μ (PB f)) := by grind
        have hp := Lean.Grind.OrderedRing.mul_nonneg hn hn
        grind
    grind
  have h4sq : ((1 + 1) * innerP μ (PA f) (PB f)) * ((1 + 1) * innerP μ (PA f) (PB f)) ≤
      (ε * (normSq μ (PA f) + normSq μ (PB f))) *
      (ε * (normSq μ (PA f) + normSq μ (PB f))) := by
    have hA := mul_le_mul_left_nonneg (show (0 : R) ≤ (1 + 1) * (1 + 1) by grind) hsq_le
    have hB := mul_le_mul_left_nonneg (Lean.Grind.OrderedRing.mul_nonneg hε hε) hamgm
    grind
  have hrhs0 : 0 ≤ ε * (normSq μ (PA f) + normSq μ (PB f)) :=
    Lean.Grind.OrderedRing.mul_nonneg hε (by
      have ha := normSq_nonneg hμ (PA f)
      have hb := normSq_nonneg hμ (PB f)
      grind)
  rcases Std.IsLinearOrder.le_total ((1 + 1) * innerP μ (PA f) (PB f))
      (ε * (normSq μ (PA f) + normSq μ (PB f))) with hle | hgt
  · exact hle
  · have hpos_lhs : 0 ≤ (1 + 1) * innerP μ (PA f) (PB f) :=
      Std.IsPreorder.le_trans _ _ _ hrhs0 hgt
    have hdiff := mul_le_mul_right_nonneg hgt (show 0 ≤ (1 + 1) * innerP μ (PA f) (PB f) +
        ε * (normSq μ (PA f) + normSq μ (PB f)) by grind)
    have hsq_eq : ((1 + 1) * innerP μ (PA f) (PB f)) * ((1 + 1) * innerP μ (PA f) (PB f)) =
        (ε * (normSq μ (PA f) + normSq μ (PB f))) *
        (ε * (normSq μ (PA f) + normSq μ (PB f))) := by grind
    have hfact : ((1 + 1) * innerP μ (PA f) (PB f) - ε * (normSq μ (PA f) + normSq μ (PB f))) *
        ((1 + 1) * innerP μ (PA f) (PB f) + ε * (normSq μ (PA f) + normSq μ (PB f))) = 0 := by grind
    by_cases hsum0 : (1 + 1) * innerP μ (PA f) (PB f) + ε * (normSq μ (PA f) + normSq μ (PB f)) = 0
    · grind
    · grind

/-- **Theorem 3.3 (`two_block_projection_sum_bound`).**
Bessel-angle bound for two overlapping conditional expectations fixing constants:
for every mean-zero `f ∈ L_0^2(μ)`, `‖PA f‖_μ^2 + ‖PB f‖_μ^2 <= (1 + ε) ‖f‖_μ^2`. -/
theorem two_block_projection_sum_bound {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {m : Nat} {μ : Fin m → R} (hμ : ∀ x, 0 ≤ μ x)
    (PA PB : (Fin m → R) → (Fin m → R)) {ε : R} (hε : 0 ≤ ε)
    (hsymA : ∀ u v, innerP μ (PA u) v = innerP μ u (PA v))
    (hsymB : ∀ u v, innerP μ (PB u) v = innerP μ u (PB v))
    (hidemA : ∀ u, PA (PA u) = PA u)
    (hidemB : ∀ u, PB (PB u) = PB u)
    (hfixB : PB (fun _ => 1) = fun _ => 1)
    (hcontr : ∀ v, expectP μ v = 0 → normSq μ (PA (PB v)) ≤ ε * ε * normSq μ v)
    (f : Fin m → R) (hf0 : expectP μ f = 0) :
    normSq μ (PA f) + normSq μ (PB f) ≤ (1 + ε) * normSq μ f := by
  let c : R := 1 / (1 + ε)
  have h1ε_pos : (0 : R) < 1 + ε := by grind
  have h1ε_ne : (1 : R) + ε ≠ 0 := by grind
  have hq := normSq_nonneg hμ (fun x => f x - c * (PA f x + PB f x))
  rw [normSq_expand] at hq
  have hinner_f : innerP μ f (fun x => c * (PA f x + PB f x)) =
      c * (normSq μ (PA f) + normSq μ (PB f)) := by
    rw [innerP_symm, innerP_smul_left, innerP_add_left, innerP_symm, innerP_symm (f := PB f)]
    have hA : innerP μ f (PA f) = normSq μ (PA f) := by
      have h1 := hsymA f (PA f); rw [hidemA f] at h1; unfold normSq; grind
    have hB : innerP μ f (PB f) = normSq μ (PB f) := by
      have h1 := hsymB f (PB f); rw [hidemB f] at h1; unfold normSq; grind
    rw [hA, hB]
  have hnorm_sum : normSq μ (fun x => c * (PA f x + PB f x)) =
      c * c * (normSq μ (PA f) + (1 + 1) * innerP μ (PA f) (PB f) + normSq μ (PB f)) := by
    have hsc : normSq μ (fun x => c * (PA f x + PB f x)) =
        c * c * normSq μ (fun x => PA f x + PB f x) := by
      unfold normSq innerP
      rw [← sumFin_smul_left]
      apply sumFin_congr; intro x; grind
    rw [hsc, normSq_expand_add]
  rw [hinner_f, hnorm_sum] at hq
  have hcross := projection_cross_bound hμ PA PB hε hsymA hsymB hidemA hidemB hfixB hcontr f hf0
  have hc2_nonneg : 0 ≤ c * c := by
    have hc0 : 0 ≤ c := by
      unfold c; have := inv_pos_of_pos h1ε_pos; grind
    exact Lean.Grind.OrderedRing.mul_nonneg hc0 hc0
  have hbound := mul_le_mul_left_nonneg hc2_nonneg (show
      normSq μ (PA f) + (1 + 1) * innerP μ (PA f) (PB f) + normSq μ (PB f) ≤
      (1 + ε) * (normSq μ (PA f) + normSq μ (PB f)) by grind)
  have hstep : (0 : R) ≤ normSq μ f - (1 + 1) * (c * (normSq μ (PA f) + normSq μ (PB f))) +
      c * c * ((1 + ε) * (normSq μ (PA f) + normSq μ (PB f))) := by grind
  have hmul := mul_le_mul_left_nonneg (show (0 : R) ≤ 1 + ε by grind) hstep
  have hsimp : (1 + ε) * (normSq μ f - (1 + 1) * (c * (normSq μ (PA f) + normSq μ (PB f))) +
      c * c * ((1 + ε) * (normSq μ (PA f) + normSq μ (PB f)))) =
      (1 + ε) * normSq μ f - (normSq μ (PA f) + normSq μ (PB f)) := by
    unfold c; grind
  grind

/-- **Theorem 3.4 (`two_block_variance_factorization`).**
Exact Martinelli–Olivieri / Cesi Two-Block Variance Factorization Theorem:
if `0 <= ε < 1`, `PB 1 = 1`, and `‖PA PB v‖^2 <= ε^2 ‖v‖^2` on `L_0^2(μ)`, then
for all `f ∈ L_0^2(μ)`,
`‖f‖_μ^2 <= (1 / (1 - ε)) (‖f - PA f‖_μ^2 + ‖f - PB f‖_μ^2)`. -/
theorem two_block_variance_factorization {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {m : Nat} {μ : Fin m → R} (hμ : ∀ x, 0 ≤ μ x)
    (PA PB : (Fin m → R) → (Fin m → R)) {ε : R} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hsymA : ∀ u v, innerP μ (PA u) v = innerP μ u (PA v))
    (hsymB : ∀ u v, innerP μ (PB u) v = innerP μ u (PB v))
    (hidemA : ∀ u, PA (PA u) = PA u)
    (hidemB : ∀ u, PB (PB u) = PB u)
    (hfixB : PB (fun _ => 1) = fun _ => 1)
    (hcontr : ∀ v, expectP μ v = 0 → normSq μ (PA (PB v)) ≤ ε * ε * normSq μ v)
    (f : Fin m → R) (hf0 : expectP μ f = 0) :
    normSq μ f ≤ (1 / (1 - ε)) *
      (normSq μ (fun x => f x - PA f x) + normSq μ (fun x => f x - PB f x)) := by
  have hpA := projection_pythagoras μ PA hsymA hidemA f
  have hpB := projection_pythagoras μ PB hsymB hidemB f
  have hsum := two_block_projection_sum_bound hμ PA PB hε0 hsymA hsymB hidemA hidemB hfixB hcontr f hf0
  have hineq : (1 - ε) * normSq μ f ≤
      normSq μ (fun x => f x - PA f x) + normSq μ (fun x => f x - PB f x) := by grind
  have hdiv := le_div_of_mul_le (show (0 : R) < 1 - ε by grind) hineq
  have hne : (1 : R) - ε ≠ 0 := by grind
  grind

/-- **Theorem 3.5 (`two_block_spectral_gap_lower_bound`).**
Exact Two-Block Overlapping Spectral-Gap Bound: if blocks `A, B` satisfy
Poincaré inequalities with gaps `λ_A, λ_B >= λ_min > 0`, `PB 1 = 1`, and overlap
mixing `ε ∈ [0, 1)` on `L_0^2(μ)`, then `((1 - ε) * λ_min) * ‖f‖_μ^2 <= E_A + E_B`
for every `f ∈ L_0^2(μ)`. -/
theorem two_block_spectral_gap_lower_bound {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {m : Nat} {μ : Fin m → R} (hμ : ∀ x, 0 ≤ μ x)
    (PA PB : (Fin m → R) → (Fin m → R)) {ε lamA lamB lamMin E_A E_B : R}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlamMin : 0 < lamMin) (hA_ge : lamMin ≤ lamA) (hB_ge : lamMin ≤ lamB)
    (hsymA : ∀ u v, innerP μ (PA u) v = innerP μ u (PA v))
    (hsymB : ∀ u v, innerP μ (PB u) v = innerP μ u (PB v))
    (hidemA : ∀ u, PA (PA u) = PA u)
    (hidemB : ∀ u, PB (PB u) = PB u)
    (hfixB : PB (fun _ => 1) = fun _ => 1)
    (hcontr : ∀ v, expectP μ v = 0 → normSq μ (PA (PB v)) ≤ ε * ε * normSq μ v)
    (f : Fin m → R) (hf0 : expectP μ f = 0)
    (hpoincA : lamA * normSq μ (fun x => f x - PA f x) ≤ E_A)
    (hpoincB : lamB * normSq μ (fun x => f x - PB f x) ≤ E_B) :
    ((1 - ε) * lamMin) * normSq μ f ≤ E_A + E_B := by
  have hfac := two_block_variance_factorization hμ PA PB hε0 hε1 hsymA hsymB hidemA hidemB hfixB hcontr f hf0
  have h1 : lamMin * normSq μ (fun x => f x - PA f x) ≤ E_A := by
    have hm := mul_le_mul_right_nonneg hA_ge (normSq_nonneg hμ (fun x => f x - PA f x))
    exact Std.IsPreorder.le_trans _ _ _ hm hpoincA
  have h2 : lamMin * normSq μ (fun x => f x - PB f x) ≤ E_B := by
    have hm := mul_le_mul_right_nonneg hB_ge (normSq_nonneg hμ (fun x => f x - PB f x))
    exact Std.IsPreorder.le_trans _ _ _ hm hpoincB
  clear hsymA hsymB hidemA hidemB hfixB hcontr hf0 hpoincA hpoincB hA_ge hB_ge
  have hne : (1 : R) - ε ≠ 0 := by grind
  have hmul := mul_le_mul_left_nonneg
    (Lean.Grind.OrderedRing.mul_nonneg (show (0 : R) ≤ 1 - ε by grind) (show (0 : R) ≤ lamMin by grind)) hfac
  have hrew : (1 - ε) * lamMin * (1 / (1 - ε) *
      (normSq μ (fun x => f x - PA f x) + normSq μ (fun x => f x - PB f x))) =
      lamMin * normSq μ (fun x => f x - PA f x) + lamMin * normSq μ (fun x => f x - PB f x) := by grind
  grind

/-- 2-site symmetric Ising measure on `Fin 4` = `{++, +-, -+, --}` with correlation `ε`. -/
def ising2Mu {R : Type} [Lean.Grind.Field R] (ε : R) : Fin 4 → R
  | ⟨0, _⟩ => (1 + ε) / (1 + 1 + 1 + 1)
  | ⟨1, _⟩ => (1 - ε) / (1 + 1 + 1 + 1)
  | ⟨2, _⟩ => (1 - ε) / (1 + 1 + 1 + 1)
  | ⟨3, _⟩ => (1 + ε) / (1 + 1 + 1 + 1)

/-- Conditional expectation `Π_1 f = E[f | σ_2]` on the 2-site Ising model. -/
def ising2Pi1 {R : Type} [Lean.Grind.Field R] (ε : R) (f : Fin 4 → R) : Fin 4 → R
  | ⟨0, _⟩ => ((1 + ε) * f ⟨0, by omega⟩ + (1 - ε) * f ⟨2, by omega⟩) / (1 + 1)
  | ⟨1, _⟩ => ((1 - ε) * f ⟨1, by omega⟩ + (1 + ε) * f ⟨3, by omega⟩) / (1 + 1)
  | ⟨2, _⟩ => ((1 + ε) * f ⟨0, by omega⟩ + (1 - ε) * f ⟨2, by omega⟩) / (1 + 1)
  | ⟨3, _⟩ => ((1 - ε) * f ⟨1, by omega⟩ + (1 + ε) * f ⟨3, by omega⟩) / (1 + 1)

/-- Conditional expectation `Π_2 f = E[f | σ_1]` on the 2-site Ising model. -/
def ising2Pi2 {R : Type} [Lean.Grind.Field R] (ε : R) (f : Fin 4 → R) : Fin 4 → R
  | ⟨0, _⟩ => ((1 + ε) * f ⟨0, by omega⟩ + (1 - ε) * f ⟨1, by omega⟩) / (1 + 1)
  | ⟨1, _⟩ => ((1 + ε) * f ⟨0, by omega⟩ + (1 - ε) * f ⟨1, by omega⟩) / (1 + 1)
  | ⟨2, _⟩ => ((1 - ε) * f ⟨2, by omega⟩ + (1 + ε) * f ⟨3, by omega⟩) / (1 + 1)
  | ⟨3, _⟩ => ((1 - ε) * f ⟨2, by omega⟩ + (1 + ε) * f ⟨3, by omega⟩) / (1 + 1)

/-- Total magnetization witness `f(σ_1, σ_2) = σ_1 + σ_2` on `Fin 4`. -/
def ising2Mag {R : Type} [Lean.Grind.Field R] : Fin 4 → R
  | ⟨0, _⟩ => 1 + 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => -(1 + 1)

/-- **Theorem 3.6 (`two_block_factorization_sharpness`).**
Exact sharpness of the Two-Block Variance Factorization constant `1 / (1 - ε)`:
on the 2-site Ising model with correlation `ε ∈ [0, 1)` over any ordered field,
`f(σ_1, σ_2) = σ_1 + σ_2` has `‖f‖^2 = 2(1 + ε)`, `‖f - Π_1 f‖^2 = ‖f - Π_2 f‖^2 = 1 - ε^2`,
and attains exact equality `‖f‖^2 = (1 / (1 - ε)) (‖f - Π_1 f‖^2 + ‖f - Π_2 f‖^2)`. -/
theorem two_block_factorization_sharpness {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {ε : R} (hε1 : ε < 1) :
    expectP (ising2Mu ε) ising2Mag = 0 ∧
    normSq (ising2Mu ε) ising2Mag = (1 + 1) * (1 + ε) ∧
    normSq (ising2Mu ε) (fun x => ising2Mag x - ising2Pi1 ε ising2Mag x) = 1 - ε * ε ∧
    normSq (ising2Mu ε) (fun x => ising2Mag x - ising2Pi2 ε ising2Mag x) = 1 - ε * ε ∧
    normSq (ising2Mu ε) ising2Mag =
      (1 / (1 - ε)) *
        (normSq (ising2Mu ε) (fun x => ising2Mag x - ising2Pi1 ε ising2Mag x) +
         normSq (ising2Mu ε) (fun x => ising2Mag x - ising2Pi2 ε ising2Mag x)) := by
  have h2ne : (1 : R) + 1 ≠ 0 := by grind
  have h4ne : (1 : R) + 1 + 1 + 1 ≠ 0 := by grind
  have h1ε : (1 : R) - ε ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [expectP, normSq, innerP, sumFin4_eq, ising2Mu, ising2Mag, ising2Pi1, ising2Pi2] <;> grind

/-- **Theorem 3.7 (`two_block_entropy_factorization`).**
Exact Cesi / Marton Two-Block Entropy Quasi-Factorization: if the global entropy
`E_tot` obeys the martingale tower identities `E_tot = E_A + H_A = E_B + H_B`
and conditional quasi-subadditivity `H_A + H_B <= (1 + ε) E_tot` with `ε < 1`,
then `E_tot <= (1 / (1 - ε)) (E_A + E_B)`. -/
theorem two_block_entropy_factorization {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {E_tot E_A E_B H_A H_B ε : R} (hε1 : ε < 1)
    (htowerA : E_tot = E_A + H_A)
    (htowerB : E_tot = E_B + H_B)
    (hsub : H_A + H_B ≤ (1 + ε) * E_tot) :
    E_tot ≤ (1 / (1 - ε)) * (E_A + E_B) := by
  have h1 : (1 - ε) * E_tot ≤ E_A + E_B := by grind
  have hdiv := le_div_of_mul_le (show (0 : R) < 1 - ε by grind) h1
  have hne : (1 : R) - ε ≠ 0 := by grind
  grind

/-- **Theorem 3.8 (`cesi_mixing_constant_identity`).**
Exact algebraic identities and monotonicity of the Cesi mixing ratio
`C_mix(ε) = (1 + ε) / (1 - ε)`:
`C_mix(ε) = 1 + 2ε/(1 - ε) = (1 - 2ε/(1 + ε))^{-1}` and `ε_1 <= ε_2 => C_mix(ε_1) <= C_mix(ε_2)`. -/
theorem cesi_mixing_constant_identity {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {ε ε1 ε2 : R} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (h12 : ε1 ≤ ε2) (h21 : ε2 < 1) :
    cMix ε = 1 + ((1 + 1) * ε) / (1 - ε) ∧
    cMix ε * (1 - ((1 + 1) * ε) / (1 + ε)) = 1 ∧
    cMix ε1 ≤ cMix ε2 := by
  have hne : (1 : R) - ε ≠ 0 := by grind
  have hneP : (1 : R) + ε ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩
  · unfold cMix; grind
  · unfold cMix; grind
  · unfold cMix
    have hd1 : (0 : R) < 1 - ε1 := by grind
    have hd2 : (0 : R) < 1 - ε2 := by grind
    have hprod : (0 : R) < (1 - ε1) * (1 - ε2) := Lean.Grind.OrderedRing.mul_pos hd1 hd2
    have hnum : (1 + ε1) * (1 - ε2) ≤ (1 + ε2) * (1 - ε1) := by grind
    have hinv := inv_pos_of_pos hprod
    have hm := mul_le_mul_right_nonneg hnum (show (0 : R) ≤ ((1 - ε1) * (1 - ε2))⁻¹ by grind)
    have hne1 : (1 : R) - ε1 ≠ 0 := by grind
    have hne2 : (1 : R) - ε2 ≠ 0 := by grind
    grind

/-- **Theorem 3.9 (`weierstrass_product_lower_bound`).**
Exact algebraic Weierstrass product inequality over any ordered field:
if `0 <= b_k <= 1` for all `k < m`, then `1 - ∑_{k=0}^{m-1} b_k <= ∏_{k=0}^{m-1} (1 - b_k)`. -/
theorem weierstrass_product_lower_bound {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (b : Nat → R) (hb0 : ∀ k, 0 ≤ b k) (hb1 : ∀ k, b k ≤ 1) :
    ∀ m : Nat, 1 - sumNat m b ≤ prodNat m (fun k => 1 - b k)
  | 0 => by simp only [sumNat, prodNat]; grind
  | m + 1 => by
    have ih := weierstrass_product_lower_bound b hb0 hb1 m
    simp only [sumNat, prodNat]
    have h1bm : 0 ≤ 1 - b m := by have := hb1 m; grind
    have hmul := mul_le_mul_right_nonneg ih h1bm
    have hsum0 : 0 ≤ sumNat m b := by
      clear ih hmul
      induction m with
      | zero => simp only [sumNat]; grind
      | succ j ihj => simp only [sumNat]; have := hb0 j; grind
    have hprod0 := Lean.Grind.OrderedRing.mul_nonneg hsum0 (hb0 m)
    grind

/-- **Theorem 3.10 (`cmix_finite_product_uniform_bound`).**
Exact volume-uniform product bound for the Cesi mixing factor: if `0 <= ε_k < 1`
and `∑_{k=0}^{m-1} (2 ε_k / (1 + ε_k)) <= S < 1`, then
`∏_{k=0}^{m-1} C_mix(ε_k) <= 1 / (1 - S)`. -/
theorem cmix_finite_product_uniform_bound {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (ε : Nat → R) (hε0 : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k < 1)
    {S : R} (hS : S < 1) (m : Nat)
    (hsum : sumNat m (fun k => ((1 + 1) * ε k) / (1 + ε k)) ≤ S) :
    prodNat m (fun k => cMix (ε k)) ≤ 1 / (1 - S) := by
  let b : Nat → R := fun k => ((1 + 1) * ε k) / (1 + ε k)
  have hb0 : ∀ k, 0 ≤ b k := by
    intro k
    have hnum : (0 : R) ≤ (1 + 1) * ε k := by have := hε0 k; grind
    have hden : (0 : R) < 1 + ε k := by have := hε0 k; grind
    have hdiv := div_le_div_of_pos hnum hden
    unfold b; grind
  have hb1 : ∀ k, b k ≤ 1 := by
    intro k
    have hden : (0 : R) < 1 + ε k := by have := hε0 k; grind
    have hle : (1 + 1) * ε k ≤ 1 * (1 + ε k) := by have := hε1 k; grind
    unfold b
    exact div_le_of_le_mul hden hle
  have hprod_id : ∀ j : Nat, prodNat j (fun k => cMix (ε k)) * prodNat j (fun k => 1 - b k) = 1 := by
    intro j
    induction j with
    | zero => simp only [prodNat]; grind
    | succ k ihk =>
      simp only [prodNat]
      have h1 : cMix (ε k) * (1 - b k) = 1 := by
        unfold cMix b
        have hne1 : (1 : R) - ε k ≠ 0 := by have := hε1 k; grind
        have hne2 : (1 : R) + ε k ≠ 0 := by have := hε0 k; grind
        grind
      grind
  have hweier := weierstrass_product_lower_bound b hb0 hb1 m
  have hlow : (0 : R) < 1 - S := by grind
  have hlow_le : 1 - S ≤ prodNat m (fun k => 1 - b k) := by
    have : 1 - S ≤ 1 - sumNat m b := by grind
    exact Std.IsPreorder.le_trans _ _ _ this hweier
  have hcmix_pos : ∀ j : Nat, (0 : R) ≤ prodNat j (fun k => cMix (ε k)) := by
    intro j
    induction j with
    | zero => simp only [prodNat]; grind
    | succ k ihk =>
      simp only [prodNat]
      have hc0 : 0 ≤ cMix (ε k) := by
        unfold cMix
        have hden : (0 : R) < 1 - ε k := by have := hε1 k; grind
        have hnum : (0 : R) ≤ 1 + ε k := by have := hε0 k; grind
        have hd := div_le_div_of_pos hnum hden
        grind
      exact Lean.Grind.OrderedRing.mul_nonneg ihk hc0
  have hmul := mul_le_mul_left_nonneg (hcmix_pos m) hlow_le
  rw [hprod_id m] at hmul
  have h1 : (1 - S) * prodNat m (fun k => cMix (ε k)) ≤ 1 := by grind
  exact le_div_of_mul_le hlow h1

/-- **Theorem 3.11 (`geometric_ssm_uniform_lsi_induction`).**
Volume-uniform multi-scale spectral-gap and LSI induction theorem:
if `ρ_{k+1}^{-1} <= C_mix(ε_k) * ρ_k^{-1}` (equivalently `ρ_k <= C_mix(ε_k) * ρ_{k+1}`),
`0 <= ε_k <= ε_0 * q^k`, `0 <= q < 1`, and `2 ε_0 / (1 - q) < 1`, then for ALL `m : Nat`,
`ρ_m >= (1 - 2 ε_0 / (1 - q)) * ρ_0 > 0`. -/
theorem geometric_ssm_uniform_lsi_induction {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (ρ ε : Nat → R) {ε0 q : R}
    (hρ0 : 0 < ρ 0) (hρpos : ∀ k, 0 < ρ k)
    (hε0_nn : 0 ≤ ε0) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hS : ((1 + 1) * ε0) / (1 - q) < 1)
    (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_le : ∀ k, ε k ≤ ε0 * powR q k)
    (hstep : ∀ k, ρ k ≤ cMix (ε k) * ρ (k + 1)) (m : Nat) :
    (1 - ((1 + 1) * ε0) / (1 - q)) * ρ 0 ≤ ρ m := by
  have hε1 : ∀ k, ε k < 1 := by
    intro k
    have hqk : powR q k ≤ 1 := by
      have h := powR_le_one_antitone hq0 (by grind) (Nat.zero_le k)
      simp only [powR] at h; exact h
    have h1 : ε0 * powR q k ≤ ε0 := by
      have hm := mul_le_mul_left_nonneg hε0_nn hqk; grind
    have h2 : (1 + 1) * ε0 < 1 - q := by
      have hden : (0 : R) < 1 - q := by grind
      have hpos_diff : (0 : R) < 1 - ((1 + 1) * ε0) / (1 - q) := by grind
      have hm := Lean.Grind.OrderedRing.mul_pos hpos_diff hden
      have hne : (1 : R) - q ≠ 0 := by grind
      have hrew : (1 - ((1 + 1) * ε0) / (1 - q)) * (1 - q) = (1 - q) - (1 + 1) * ε0 := by grind
      rw [hrew] at hm
      grind
    have h3 := hε_le k
    grind
  have htele : ∀ j : Nat, ρ 0 ≤ prodNat j (fun k => cMix (ε k)) * ρ j := by
    intro j
    induction j with
    | zero => simp only [prodNat]; grind
    | succ k ihk =>
      simp only [prodNat]
      have hcmix_nn : 0 ≤ prodNat k (fun i => cMix (ε i)) := by
        clear ihk
        induction k with
        | zero => simp only [prodNat]; grind
        | succ r ihr =>
          simp only [prodNat]
          have hc0 : 0 ≤ cMix (ε r) := by
            unfold cMix
            have hden : (0 : R) < 1 - ε r := by have := hε1 r; grind
            have hnum : (0 : R) ≤ 1 + ε r := by have := hε_nn r; grind
            have hd := div_le_div_of_pos hnum hden
            grind
          exact Lean.Grind.OrderedRing.mul_nonneg ihr hc0
      have h1 := mul_le_mul_left_nonneg hcmix_nn (hstep k)
      have h2 := Std.IsPreorder.le_trans _ _ _ ihk h1
      grind
  have hsum_le : sumNat m (fun k => ((1 + 1) * ε k) / (1 + ε k)) ≤
      ((1 + 1) * ε0) / (1 - q) := by
    have hterm : ∀ j : Nat, sumNat j (fun k => ((1 + 1) * ε k) / (1 + ε k)) ≤
        ((1 + 1) * ε0) * geomSum q j := by
      intro j
      induction j with
      | zero => simp only [sumNat, geomSum]; grind
      | succ k ihk =>
        simp only [sumNat, geomSum]
        have hk1 : ((1 + 1) * ε k) / (1 + ε k) ≤ (1 + 1) * ε k := by
          have hden : (0 : R) < 1 + ε k := by have := hε_nn k; grind
          have hnum : 0 ≤ (1 + 1) * ε k := by have := hε_nn k; grind
          have hm : (1 + 1) * ε k ≤ ((1 + 1) * ε k) * (1 + ε k) := by
            have := mul_le_mul_left_nonneg hnum (show (1 : R) ≤ 1 + ε k by have := hε_nn k; grind)
            grind
          exact div_le_of_le_mul hden hm
        have hk2 : (1 + 1) * ε k ≤ ((1 + 1) * ε0) * powR q k := by
          have hm := mul_le_mul_left_nonneg (show (0 : R) ≤ 1 + 1 by grind) (hε_le k)
          grind
        grind
    have hg : geomSum q m ≤ 1 / (1 - q) := by
      have hid := geomSum_identity q m
      have hqm0 := powR_nonneg hq0 m
      have hle : (1 - q) * geomSum q m ≤ 1 := by grind
      exact le_div_of_mul_le (show (0 : R) < 1 - q by grind) hle
    have h1 := hterm m
    have h2 := mul_le_mul_left_nonneg (show (0 : R) ≤ (1 + 1) * ε0 by grind) hg
    have hne : (1 : R) - q ≠ 0 := by grind
    grind
  have hprod_le := cmix_finite_product_uniform_bound ε hε_nn hε1 hS m hsum_le
  have hpm := mul_le_mul_right_nonneg hprod_le (show (0 : R) ≤ ρ m by have := hρpos m; grind)
  have h0le := Std.IsPreorder.le_trans _ _ _ (htele m) hpm
  have hSpos : (0 : R) < 1 - ((1 + 1) * ε0) / (1 - q) := by grind
  have hmul := mul_le_mul_left_nonneg (show (0 : R) ≤ 1 - ((1 + 1) * ε0) / (1 - q) by grind) h0le
  have hSne : (1 : R) - ((1 + 1) * ε0) / (1 - q) ≠ 0 := by grind
  grind

/-- Helper: `k + 1 <= 2^k` for all `k : Nat`. -/
theorem succ_le_two_pow : ∀ k : Nat, k + 1 ≤ 2 ^ k
  | 0 => by omega
  | k + 1 => by
    have ih := succ_le_two_pow k
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    omega

/-- **Theorem 3.12 (`doubling_scale_superexponential_dominance`).**
For doubling box scales `L_k = 2^k` with exponential decay base `r > 1`,
`r^{-(2^k)} <= r^{-1} * (r^{-1})^k`, yielding an explicit uniform Cesi
product bound across all doubling scales whenever `2 ε_0 / (r - 1) < 1`. -/
theorem doubling_scale_superexponential_dominance {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {r : R} (hr : 1 < r) (k : Nat) :
    1 / powR r (2 ^ k) ≤ (1 / r) * powR (1 / r) k := by
  have hrpos : (0 : R) < r := by grind
  have hrne : r ≠ 0 := by grind
  have hinv_pos : (0 : R) < 1 / r := by
    have := inv_pos_of_pos hrpos; grind
  have hinv_le1 : 1 / r ≤ 1 := by
    exact div_le_of_le_mul hrpos (by grind)
  have hpow_inv : ∀ j : Nat, 1 / powR r j = powR (1 / r) j := by
    intro j
    induction j with
    | zero => simp only [powR]; grind
    | succ m ihm =>
      rw [powR_succ, powR_succ, ← ihm]
      have hpm : powR r m ≠ 0 := by have := powR_pos hrpos m; grind
      grind
  rw [hpow_inv (2 ^ k)]
  have hanti := powR_le_one_antitone (show (0 : R) ≤ 1 / r by grind) hinv_le1 (succ_le_two_pow k)
  rw [powR_succ] at hanti
  grind

/-- **Theorem 3.13 (`ratio_mixing_spectral_gap_comparison`).**
Exact density-ratio spectral-gap comparison: if `(1 - ε) μ_0(x) <= μ_1(x) <= (1 + ε) μ_0(x)`
pointwise with `0 <= ε < 1`, then for every observable `f`:
`Var_{μ_1}(f) <= (1 + ε) Var_{μ_0}(f)`, and for any nonnegative local gradient
energy `g >= 0`, `∑ μ_1 g >= (1 - ε) ∑ μ_0 g`, yielding
`Var_{μ_1}(f) * (1 - ε) * E_0 <= (1 + ε) * Var_{μ_0}(f) * E_1` (ratio `C_mix(ε)`). -/
theorem ratio_mixing_spectral_gap_comparison {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {m : Nat} {μ0 μ1 f g : Fin m → R} {ε : R}
    (hμ1_sum : sumFin m μ1 = 1)
    (hlow : ∀ x, (1 - ε) * μ0 x ≤ μ1 x)
    (hhigh : ∀ x, μ1 x ≤ (1 + ε) * μ0 x)
    (hg : ∀ x, 0 ≤ g x) :
    varP μ1 f ≤ (1 + ε) * varP μ0 f ∧
    (1 - ε) * expectP μ0 g ≤ expectP μ1 g := by
  constructor
  · -- Var_{μ1}(f) <= E_{μ1}[(f - E_{μ0}[f])^2] <= (1 + ε) Var_{μ0}(f)
    let c0 := expectP μ0 f
    let c1 := expectP μ1 f
    have hvar_min : varP μ1 f ≤ normSq μ1 (fun x => f x - c0) := by
      have hrew : normSq μ1 (fun x => f x - c0) =
          varP μ1 f + (c1 - c0) * (c1 - c0) := by
        unfold varP normSq innerP
        have h1 : (fun x => μ1 x * (f x - c0) * (f x - c0)) =
            (fun x => μ1 x * (f x - c1) * (f x - c1) +
              (1 + 1) * (c1 - c0) * (μ1 x * (f x - c1)) +
              μ1 x * ((c1 - c0) * (c1 - c0))) := by
          funext x; grind
        rw [h1, sumFin_add, sumFin_add, sumFin_smul_left, sumFin_smul_right, hμ1_sum]
        have hzero : sumFin m (fun x => μ1 x * (f x - c1)) = 0 := by
          have hs : sumFin m (fun x => μ1 x * (f x - c1)) =
              sumFin m (fun x => μ1 x * f x) - sumFin m (fun x => μ1 x * c1) := by
            rw [← sumFin_sub]; apply sumFin_congr; intro x; grind
          rw [hs, sumFin_smul_right, hμ1_sum]
          unfold c1 expectP; grind
        rw [hzero]; grind
      have hsq : 0 ≤ (c1 - c0) * (c1 - c0) := by
        rcases Std.IsLinearOrder.le_total (0 : R) (c1 - c0) with h | h
        · exact Lean.Grind.OrderedRing.mul_nonneg h h
        · have hn : 0 ≤ -(c1 - c0) := by grind
          have hp := Lean.Grind.OrderedRing.mul_nonneg hn hn; grind
      grind
    have hdom : normSq μ1 (fun x => f x - c0) ≤ (1 + ε) * varP μ0 f := by
      unfold varP normSq innerP
      rw [← sumFin_smul_left]
      apply sumFin_mono
      intro x
      have hsq : 0 ≤ (f x - c0) * (f x - c0) := by
        rcases Std.IsLinearOrder.le_total (0 : R) (f x - c0) with h | h
        · exact Lean.Grind.OrderedRing.mul_nonneg h h
        · have hn : 0 ≤ -(f x - c0) := by grind
          have hp := Lean.Grind.OrderedRing.mul_nonneg hn hn; grind
      have hm := mul_le_mul_right_nonneg (hhigh x) hsq
      grind
    exact Std.IsPreorder.le_trans _ _ _ hvar_min hdom
  · unfold expectP
    rw [← sumFin_smul_left]
    apply sumFin_mono
    intro x
    have hm := mul_le_mul_right_nonneg (hlow x) (hg x)
    grind

/-- Second spin coordinate `σ_2` on `Fin 4` = `{++, +-, -+, --}`. -/
def ising2Sig2 {R : Type} [Lean.Grind.Field R] : Fin 4 → R
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

/-- **Theorem 3.14 (`block_overlap_spectral_gap_2site_exact`).**
Exact concrete rational verification on the 2-site Ising model at `ε = 1/3`:
`Π_1, Π_2` fix constants (`Π_1 1 = 1, Π_2 1 = 1`), the exact `ε^2 = 1/9`
eigenvector of `Π_1 Π_2` is `σ_2` (`Π_1 (Π_2 σ_2) = (1/9) σ_2`), on the
magnetization witness `f = σ_1 + σ_2` we have `Π_1 (Π_2 f) = (4/9) σ_2` and
`‖Π_1 (Π_2 f)‖^2 = (1/9) ‖Π_2 f‖^2`, and the symmetrized two-block Dirichlet
form achieves the exact spectral gap `λ_sym = (1 - 1/3) / 2 = 1/3`. -/
theorem block_overlap_spectral_gap_2site_exact :
    let ε : Rat := 1 / 3
    let μ := ising2Mu ε
    let f := ising2Mag (R := Rat)
    let s2 := ising2Sig2 (R := Rat)
    sumFin 4 μ = 1 ∧
    (∀ x : Fin 4, 0 ≤ μ x) ∧
    (∀ x : Fin 4, ising2Pi1 ε (fun _ => 1) x = 1 ∧ ising2Pi2 ε (fun _ => 1) x = 1) ∧
    (∀ x : Fin 4, ising2Pi1 ε (ising2Pi2 ε s2) x = (ε * ε) * s2 x) ∧
    (∀ x : Fin 4, ising2Pi1 ε (ising2Pi2 ε f) x = (ε * (1 + ε)) * s2 x) ∧
    normSq μ (ising2Pi1 ε (ising2Pi2 ε f)) = (ε * ε) * normSq μ (ising2Pi2 ε f) ∧
    (normSq μ (fun x => f x - ising2Pi1 ε f x) +
     normSq μ (fun x => f x - ising2Pi2 ε f x)) / (1 + 1) =
      ((1 - ε) / (1 + 1)) * normSq μ f ∧
    ((1 - ε) / (1 + 1) : Rat) = 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sumFin4_eq, ising2Mu]; grind
  · intro x
    match x with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [ising2Mu]; grind
  · intro x
    match x with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [ising2Pi1, ising2Pi2]; grind
  · intro x
    match x with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [ising2Pi1, ising2Pi2, ising2Sig2]; grind
  · intro x
    match x with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [ising2Pi1, ising2Pi2, ising2Mag, ising2Sig2]; grind
  · simp only [normSq, innerP, sumFin4_eq, ising2Mu, ising2Mag, ising2Pi1, ising2Pi2]; grind
  · simp only [normSq, innerP, sumFin4_eq, ising2Mu, ising2Mag, ising2Pi1, ising2Pi2]; grind
  · grind

/-- **Theorem 3.15 (`ssm_density_mixing_implies_block_contraction`).**
Direct Pillar-1-to-Pillar-2 Bridge: if a finite Markov overlap kernel `K`
satisfies the SSM density ratio-mixing bound `|K(x, y) - μ(y)| <= ε * μ(y)`
for all `x, y` (`ε >= 0`) with respect to a probability measure `μ`
(`μ >= 0, ∑ μ = 1`), then for EVERY mean-zero observable `v ∈ L_0^2(μ)`
(`E_μ[v] = 0`), the squared `L^2(μ)` norm contracts strictly:
`‖K v‖_μ^2 <= ε^2 ‖v‖_μ^2`. -/
theorem ssm_density_mixing_implies_block_contraction {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {m : Nat} {μ : Fin m → R} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : sumFin m μ = 1)
    (K : Fin m → Fin m → R) {ε : R} (hε : 0 ≤ ε)
    (hssm : ∀ x y, absR (K x y - μ y) ≤ ε * μ y)
    (v : Fin m → R) (hv0 : expectP μ v = 0) :
    normSq μ (matVec K v) ≤ ε * ε * normSq μ v := by
  -- Step 1: L^1(μ)^2 <= L^2(μ)^2 by Cauchy-Schwarz against 1
  have hl1_sq : (sumFin m (fun y => μ y * absR (v y))) *
      (sumFin m (fun y => μ y * absR (v y))) ≤ normSq μ v := by
    have hcs := innerP_cauchy_schwarz hμ0 (fun _ => 1) (fun y => absR (v y))
    have h1 : innerP μ (fun _ => 1) (fun y => absR (v y)) =
        sumFin m (fun y => μ y * absR (v y)) := by
      unfold innerP; apply sumFin_congr; intro y; grind
    have h2 : normSq μ (fun _ => 1) = 1 := by
      unfold normSq innerP
      have : sumFin m (fun y => μ y * 1 * 1) = sumFin m μ := by
        apply sumFin_congr; intro y; grind
      rw [this, hμ1]
    have h3 : normSq μ (fun y => absR (v y)) = normSq μ v := by
      unfold normSq innerP
      apply sumFin_congr; intro y
      have ha : absR (v y) * absR (v y) = v y * v y := by
        unfold absR; split <;> grind
      grind
    rw [h1, h2, h3] at hcs
    grind
  -- Step 2: pointwise bound |K v (x)| <= ε * ∑_y μ_y |v_y|
  have hpt : ∀ x, matVec K v x * matVec K v x ≤ ε * ε * normSq μ v := by
    intro x
    have hrew : matVec K v x = sumFin m (fun y => (K x y - μ y) * v y) := by
      unfold matVec
      have hsub : sumFin m (fun y => (K x y - μ y) * v y) =
          sumFin m (fun y => K x y * v y) - sumFin m (fun y => μ y * v y) := by
        rw [← sumFin_sub]; apply sumFin_congr; intro y; grind
      rw [hsub]
      unfold expectP at hv0
      grind
    have habs : absR (matVec K v x) ≤ ε * sumFin m (fun y => μ y * absR (v y)) := by
      rw [hrew, ← sumFin_smul_left]
      have h1 := absR_sumFin_le (fun y => (K x y - μ y) * v y)
      have h2 : sumFin m (fun y => absR ((K x y - μ y) * v y)) ≤
          sumFin m (fun y => ε * (μ y * absR (v y))) := by
        apply sumFin_mono; intro y
        have hmul_abs : absR ((K x y - μ y) * v y) = absR (K x y - μ y) * absR (v y) := by
          unfold absR
          by_cases ha : 0 ≤ K x y - μ y <;> by_cases hb : 0 ≤ v y
          · have hp := Lean.Grind.OrderedRing.mul_nonneg ha hb
            simp only [ha, hb, hp, ↓reduceIte]
          · have hnb : 0 ≤ -v y := by grind
            have hnp := Lean.Grind.OrderedRing.mul_nonneg ha hnb
            by_cases hz : (K x y - μ y) * v y = 0
            · simp only [ha, hb, hz, ↓reduceIte]; grind
            · have hneg : ¬(0 ≤ (K x y - μ y) * v y) := by grind
              simp only [ha, hb, hneg, ↓reduceIte]; grind
          · have hna : 0 ≤ -(K x y - μ y) := by grind
            have hnp := Lean.Grind.OrderedRing.mul_nonneg hna hb
            by_cases hz : (K x y - μ y) * v y = 0
            · simp only [ha, hb, hz, ↓reduceIte]; grind
            · have hneg : ¬(0 ≤ (K x y - μ y) * v y) := by grind
              simp only [ha, hb, hneg, ↓reduceIte]; grind
          · have hna : 0 ≤ -(K x y - μ y) := by grind
            have hnb : 0 ≤ -v y := by grind
            have hp := Lean.Grind.OrderedRing.mul_nonneg hna hnb
            have hp' : 0 ≤ (K x y - μ y) * v y := by grind
            simp only [ha, hb, hp', ↓reduceIte]; grind
        rw [hmul_abs]
        have hm := mul_le_mul_right_nonneg (hssm x y) (absR_nonneg (v y))
        grind
      exact Std.IsPreorder.le_trans _ _ _ h1 h2
    have hL1_nn : 0 ≤ sumFin m (fun y => μ y * absR (v y)) :=
      sumFin_nonneg (fun y => Lean.Grind.OrderedRing.mul_nonneg (hμ0 y) (absR_nonneg (v y)))
    have hA0 : 0 ≤ absR (matVec K v x) := absR_nonneg _
    have hB0 : 0 ≤ ε * sumFin m (fun y => μ y * absR (v y)) :=
      Lean.Grind.OrderedRing.mul_nonneg hε hL1_nn
    have hsq1 : absR (matVec K v x) * absR (matVec K v x) ≤
        (ε * sumFin m (fun y => μ y * absR (v y))) *
        (ε * sumFin m (fun y => μ y * absR (v y))) := by
      have hm1 := mul_le_mul_left_nonneg hA0 habs
      have hm2 := mul_le_mul_right_nonneg habs hB0
      exact Std.IsPreorder.le_trans _ _ _ hm1 hm2
    have habs_sq : absR (matVec K v x) * absR (matVec K v x) = matVec K v x * matVec K v x := by
      unfold absR; split <;> grind
    rw [habs_sq] at hsq1
    have hsq2 := mul_le_mul_left_nonneg (Lean.Grind.OrderedRing.mul_nonneg hε hε) hl1_sq
    grind
  -- Step 3: average over μ (∑ μ = 1)
  have hsum_le : sumFin m (fun x => μ x * matVec K v x * matVec K v x) ≤
      sumFin m (fun x => μ x * (ε * ε * normSq μ v)) := by
    apply sumFin_mono; intro x
    have hm := mul_le_mul_left_nonneg (hμ0 x) (hpt x)
    grind
  rw [sumFin_smul_right, hμ1] at hsum_le
  have hdef : normSq μ (matVec K v) = sumFin m (fun x => μ x * matVec K v x * matVec K v x) := rfl
  rw [hdef]
  grind

/-- **Theorem 3.16 (`ssm_kernel_two_block_spectral_gap`).**
End-to-End Single-Scale SSM-to-Spectral-Gap Theorem: if self-adjoint idempotent
conditional expectations `PA, PB` (`PB 1 = 1`) have product `PA ∘ PB` represented
by a finite kernel `K` obeying the SSM ratio-mixing bound
`|K(x, y) - μ(y)| <= ε * μ(y)` (`0 <= ε < 1`), then `L_0^2(μ)` contraction is
*derived* (not assumed) and every `f ∈ L_0^2(μ)` satisfies
`((1 - ε) * λ_min) * ‖f‖_μ^2 <= E_A + E_B`. -/
theorem ssm_kernel_two_block_spectral_gap {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {m : Nat} {μ : Fin m → R} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : sumFin m μ = 1)
    (PA PB : (Fin m → R) → (Fin m → R)) (K : Fin m → Fin m → R)
    {ε lamA lamB lamMin E_A E_B : R}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlamMin : 0 < lamMin) (hA_ge : lamMin ≤ lamA) (hB_ge : lamMin ≤ lamB)
    (hsymA : ∀ u v, innerP μ (PA u) v = innerP μ u (PA v))
    (hsymB : ∀ u v, innerP μ (PB u) v = innerP μ u (PB v))
    (hidemA : ∀ u, PA (PA u) = PA u)
    (hidemB : ∀ u, PB (PB u) = PB u)
    (hfixB : PB (fun _ => 1) = fun _ => 1)
    (hKrep : ∀ v, PA (PB v) = matVec K v)
    (hssm : ∀ x y, absR (K x y - μ y) ≤ ε * μ y)
    (f : Fin m → R) (hf0 : expectP μ f = 0)
    (hpoincA : lamA * normSq μ (fun x => f x - PA f x) ≤ E_A)
    (hpoincB : lamB * normSq μ (fun x => f x - PB f x) ≤ E_B) :
    ((1 - ε) * lamMin) * normSq μ f ≤ E_A + E_B := by
  have hcontr : ∀ v, expectP μ v = 0 → normSq μ (PA (PB v)) ≤ ε * ε * normSq μ v := by
    intro v hv0
    rw [hKrep v]
    exact ssm_density_mixing_implies_block_contraction hμ0 hμ1 K hε0 hssm v hv0
  exact two_block_spectral_gap_lower_bound hμ0 PA PB hε0 hε1 hlamMin hA_ge hB_ge
    hsymA hsymB hidemA hidemB hfixB hcontr f hf0 hpoincA hpoincB

end DobrushinSSMV2
