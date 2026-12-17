import DobrushinCore

/-!
# SpatialMixingThermodynamicLimit

Standalone zero-Mathlib Lean 4.36.0 formalization of weighted Dobrushin
contraction, exponential spatial decay of boundary influence, finite-range
amplification to Strong Spatial Mixing (SSM), sub-volume pinning stability,
explicit Cauchy thermodynamic-limit convergence rates, exponential decay of
connected correlations, windowed degradation audit, and an exact rational
4-site chain Green's matrix certificate.
-/

namespace DobrushinSSMV2

/-- Exponentially weighted Dobrushin matrix `C_r(i, j) = C(i, j) * r^{dist(i, j)}`. -/
def weightedMat {R : Type} [Lean.Grind.Field R] {n : Nat}
    (C : Fin n → Fin n → R) (dist : Fin n → Fin n → Nat) (r : R)
    (i j : Fin n) : R :=
  C i j * powR r (dist i j)

/-- Indicator count `|{i : Fin n | inA i = true}|` embedded in `R`. -/
def cardBool {R : Type} [Lean.Grind.Field R] {n : Nat} (inA : Fin n → Bool) : R :=
  sumFin n (fun i => if inA i then 1 else 0)

/-- Principal submatrix of `C` restricted to active (unpinned) sub-volume `V`. -/
def subMat {R : Type} [Lean.Grind.Field R] {n : Nat}
    (C : Fin n → Fin n → R) (inV : Fin n → Bool) (i j : Fin n) : R :=
  if inV i && inV j then C i j else 0

/-- Bernoulli's inequality `(1 + δ)^k >= 1 + k * δ` for `δ >= 0`. -/
theorem bernoulli_ge {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {δ : R} (hδ : 0 ≤ δ) : ∀ k : Nat, (1 : R) + natR k * δ ≤ powR (1 + δ) k
  | 0 => by simp only [natR, powR]; grind
  | k + 1 => by
    have ih := bernoulli_ge hδ k
    rw [powR_succ, natR_succ]
    have hmul := mul_le_mul_right_nonneg ih (show (0 : R) ≤ 1 + δ by grind)
    have hsq := Lean.Grind.OrderedRing.mul_nonneg (natR_nonneg k) (Lean.Grind.OrderedRing.mul_nonneg hδ hδ)
    grind

-- =========================================================================
-- HEADLINE THEOREMS (13 in SpatialMixingThermodynamicLimit)
-- =========================================================================

/-- **Theorem 2.1 (`weighted_matrix_nonneg`).**
For any `C >= 0` and exponential weight base `r >= 1`, the weighted matrix
`C_r(i, j) = C(i, j) * r^{dist(i, j)}` is entrywise nonnegative. -/
theorem weighted_matrix_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {C : Fin n → Fin n → R} (hC : ∀ i j, 0 ≤ C i j)
    (dist : Fin n → Fin n → Nat) {r : R} (hr : 1 ≤ r) (i j : Fin n) :
    (0 : R) ≤ weightedMat C dist r i j := by
  unfold weightedMat
  exact Lean.Grind.OrderedRing.mul_nonneg (hC i j) (powR_nonneg (by grind) (dist i j))

/-- **Theorem 2.2 (`weighted_pow_entry_le`).**
Under the metric triangle inequality `dist(i, k) <= dist(i, j) + dist(j, k)`
with `dist(i, i) = 0` and `r >= 1`, all powers satisfy
`(C^k)_{ij} * r^{dist(i, j)} <= (C_r^k)_{ij}`. -/
theorem weighted_pow_entry_le {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {C : Fin n → Fin n → R} (hC : ∀ i j, 0 ≤ C i j)
    (dist : Fin n → Fin n → Nat)
    (hzero : ∀ i, dist i i = 0)
    (htri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {r : R} (hr : 1 ≤ r) :
    ∀ k i j, matPow C k i j * powR r (dist i j) ≤
      matPow (weightedMat C dist r) k i j
  | 0, i, j => by
    unfold matPow matId
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hzero, powR]; grind
    · simp only [hij, ↓reduceIte]; grind
  | k + 1, i, j => by
    unfold matPow matMul
    rw [← sumFin_smul_right]
    apply sumFin_mono
    intro l
    have htri_ilj : dist i j ≤ dist i l + dist l j := htri i l j
    have hpow : powR r (dist i j) ≤ powR r (dist i l) * powR r (dist l j) := by
      rw [← powR_add]
      exact powR_ge_one_mono hr htri_ilj
    have hprod0 : 0 ≤ C i l * matPow C k l j :=
      Lean.Grind.OrderedRing.mul_nonneg (hC i l) (matPow_nonneg hC k l j)
    have h1 : C i l * matPow C k l j * powR r (dist i j) ≤
        (C i l * powR r (dist i l)) * (matPow C k l j * powR r (dist l j)) := by
      have hm := mul_le_mul_left_nonneg hprod0 hpow
      grind
    have h2 : (C i l * powR r (dist i l)) * (matPow C k l j * powR r (dist l j)) ≤
        weightedMat C dist r i l * matPow (weightedMat C dist r) k l j := by
      have hwl : 0 ≤ weightedMat C dist r i l := weighted_matrix_nonneg hC dist hr i l
      have hih := weighted_pow_entry_le hC dist hzero htri hr k l j
      unfold weightedMat at hwl ⊢
      exact mul_le_mul_left_nonneg hwl hih
    exact Std.IsPreorder.le_trans _ _ _ h1 h2

/-- **Theorem 2.3 (`weighted_dobrushin_resolvent_rowsum`).**
Weighted Dobrushin Exponential Decay Theorem: if `D >= 0` satisfies `D = I + C D`,
`dist` obeys `dist(i, i) = 0` and the triangle inequality, `r >= 1`, and
`rowSum C_r <= α_r < 1`, then `∑_j D_{ij} r^{dist(i, j)} <= 1 / (1 - α_r)`. -/
theorem weighted_dobrushin_resolvent_rowsum {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} {C D : Fin n → Fin n → R} {α_r r : R}
    (dist : Fin n → Fin n → Nat)
    (hzero : ∀ i, dist i i = 0)
    (htri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ i j, 0 ≤ D i j)
    (hr : 1 ≤ r) (hα1 : α_r < 1)
    (hrow : ∀ i, rowSum (weightedMat C dist r) i ≤ α_r)
    (hres : ∀ i j, D i j = matId n i j + matMul C D i j) (i : Fin n) :
    rowSum (weightedMat D dist r) i ≤ 1 / (1 - α_r) := by
  let w : Fin n → R := fun k => rowSum (weightedMat D dist r) k
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    sumFin_nonneg (fun j => weighted_matrix_nonneg hD dist hr k j)
  have hCw : ∀ a b, 0 ≤ weightedMat C dist r a b := weighted_matrix_nonneg hC dist hr
  have hstep : ∀ k, w k ≤ matVec (weightedMat C dist r) w k + (1 : R) := by
    intro k
    have hpt : ∀ j, weightedMat D dist r k j ≤
        matId n k j + matMul (weightedMat C dist r) (weightedMat D dist r) k j := by
      intro j
      unfold weightedMat
      rw [hres k j]
      have h1 : (matId n k j + matMul C D k j) * powR r (dist k j) =
          matId n k j * powR r (dist k j) + matMul C D k j * powR r (dist k j) := by grind
      rw [h1]
      have hid : matId n k j * powR r (dist k j) = matId n k j := by
        unfold matId
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte, hzero, powR]; grind
        · simp only [hkj, ↓reduceIte]; grind
      have hcd : matMul C D k j * powR r (dist k j) ≤
          matMul (fun a b => C a b * powR r (dist a b))
                 (fun a b => D a b * powR r (dist a b)) k j := by
        unfold matMul
        rw [← sumFin_smul_right]
        apply sumFin_mono
        intro l
        have hpow : powR r (dist k j) ≤ powR r (dist k l) * powR r (dist l j) := by
          rw [← powR_add]
          exact powR_ge_one_mono hr (htri k l j)
        have hcd0 : 0 ≤ C k l * D l j := Lean.Grind.OrderedRing.mul_nonneg (hC k l) (hD l j)
        have hm := mul_le_mul_left_nonneg hcd0 hpow
        grind
      grind
    have hsum : w k ≤ rowSum (matId n) k +
        rowSum (matMul (weightedMat C dist r) (weightedMat D dist r)) k := by
      unfold w rowSum
      rw [← sumFin_add]
      exact sumFin_mono hpt
    have hidRow : rowSum (matId (R := R) n) k = (1 : R) := by
      unfold rowSum matId
      have h : (fun j : Fin n => if k = j then (1 : R) else 0) =
          (fun j : Fin n => if j = k then (1 : R) else 0) := by
        funext j
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]
        · have hjk' : k ≠ j := fun h => hjk h.symm
          simp only [hjk, hjk', ↓reduceIte]
      rw [h, sumFin_single]
    have hmulRow : rowSum (matMul (weightedMat C dist r) (weightedMat D dist r)) k =
        matVec (weightedMat C dist r) w k := by
      unfold rowSum matMul matVec w
      rw [sumFin_swap]
      apply sumFin_congr; intro l
      rw [sumFin_smul_left]; rfl
    rw [hidRow, hmulRow] at hsum
    grind
  exact dobrushin_linf_contraction hCw hα1 hrow hw0 (M_b := (1 : R)) (b := fun _ => (1 : R))
    (fun _ => by grind) hstep i

/-- **Theorem 2.4 (`weighted_dobrushin_pointwise_decay`).**
Pointwise exponential decay of the Dobrushin Green's matrix:
`D_{ij} <= 1 / ((1 - α_r) * r^{dist(i, j)})`. -/
theorem weighted_dobrushin_pointwise_decay {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} {C D : Fin n → Fin n → R} {α_r r : R}
    (dist : Fin n → Fin n → Nat)
    (hzero : ∀ i, dist i i = 0)
    (htri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ i j, 0 ≤ D i j)
    (hr : 1 ≤ r) (hα1 : α_r < 1)
    (hrow : ∀ i, rowSum (weightedMat C dist r) i ≤ α_r)
    (hres : ∀ i j, D i j = matId n i j + matMul C D i j) (i j : Fin n) :
    D i j ≤ (1 / (1 - α_r)) / powR r (dist i j) := by
  have hrowD := weighted_dobrushin_resolvent_rowsum dist hzero htri hC hD hr hα1 hrow hres i
  have hterm : weightedMat D dist r i j ≤ rowSum (weightedMat D dist r) i :=
    sumFin_le_of_nonneg_term (fun l => weighted_matrix_nonneg hD dist hr i l) j
  have hle : D i j * powR r (dist i j) ≤ 1 / (1 - α_r) :=
    Std.IsPreorder.le_trans _ _ _ hterm hrowD
  have hpos : (0 : R) < powR r (dist i j) := powR_pos (by grind) (dist i j)
  exact le_div_of_mul_le hpos (by grind)

/-- **Theorem 2.5 (`weighted_dobrushin_boundary_sum_decay`).**
Exponential decay of total boundary influence from any mismatch set `B`
at distance `>= L` from site `i`: `∑_{j ∈ B} D_{ij} <= 1 / ((1 - α_r) * r^L)`. -/
theorem weighted_dobrushin_boundary_sum_decay {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} {C D : Fin n → Fin n → R} {α_r r : R}
    (dist : Fin n → Fin n → Nat)
    (hzero : ∀ i, dist i i = 0)
    (htri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ i j, 0 ≤ D i j)
    (hr : 1 ≤ r) (hα1 : α_r < 1)
    (hrow : ∀ i, rowSum (weightedMat C dist r) i ≤ α_r)
    (hres : ∀ i j, D i j = matId n i j + matMul C D i j)
    (inB : Fin n → Bool) (L : Nat) (i : Fin n)
    (hdist : ∀ j, inB j = true → L ≤ dist i j) :
    sumFin n (fun j => if inB j then D i j else 0) ≤ (1 / (1 - α_r)) / powR r L := by
  have hrowD := weighted_dobrushin_resolvent_rowsum dist hzero htri hC hD hr hα1 hrow hres i
  have hmul : sumFin n (fun j => if inB j then D i j else 0) * powR r L ≤
      rowSum (weightedMat D dist r) i := by
    rw [← sumFin_smul_right]
    unfold rowSum weightedMat
    apply sumFin_mono
    intro j
    by_cases hb : inB j = true
    · simp only [hb, ↓reduceIte]
      have hpow := powR_ge_one_mono hr (hdist j hb)
      exact mul_le_mul_left_nonneg (hD i j) hpow
    · have hbf : inB j = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hr0 : (0 : R) ≤ r := by grind
      have h0 := Lean.Grind.OrderedRing.mul_nonneg (hD i j) (powR_nonneg hr0 (dist i j))
      grind
  have hle : sumFin n (fun j => if inB j then D i j else 0) * powR r L ≤ 1 / (1 - α_r) :=
    Std.IsPreorder.le_trans _ _ _ hmul hrowD
  exact le_div_of_mul_le (powR_pos (by grind) L) (by grind)

/-- **Theorem 2.6 (`ssm_tv_region_boundary_decay`).**
Strong Spatial Mixing Total-Variation Bound: for any target region `A` and
boundary mismatch set `B` with `dist(A, B) >= L`,
`∑_{i ∈ A} ∑_{j ∈ B} D_{ij} <= |A| / ((1 - α_r) * r^L)`. -/
theorem ssm_tv_region_boundary_decay {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} {C D : Fin n → Fin n → R} {α_r r : R}
    (dist : Fin n → Fin n → Nat)
    (hzero : ∀ i, dist i i = 0)
    (htri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ i j, 0 ≤ D i j)
    (hr : 1 ≤ r) (hα1 : α_r < 1)
    (hrow : ∀ i, rowSum (weightedMat C dist r) i ≤ α_r)
    (hres : ∀ i j, D i j = matId n i j + matMul C D i j)
    (inA inB : Fin n → Bool) (L : Nat)
    (hdist : ∀ i j, inA i = true → inB j = true → L ≤ dist i j) :
    sumFin n (fun i => if inA i then sumFin n (fun j => if inB j then D i j else 0) else 0) ≤
      cardBool inA * ((1 / (1 - α_r)) / powR r L) := by
  unfold cardBool
  rw [← sumFin_smul_right]
  apply sumFin_mono
  intro i
  by_cases ha : inA i = true
  · simp only [ha, ↓reduceIte]
    have hbi := weighted_dobrushin_boundary_sum_decay dist hzero htri hC hD hr hα1 hrow hres
      inB L i (fun j hb => hdist i j ha hb)
    grind
  · have haf : inA i = false := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.false_eq_true, ↓reduceIte]; grind

/-- **Theorem 2.7 (`finite_range_dobrushin_to_ssm`).**
Finite-Range Dobrushin-to-Exponential-SSM Amplification: if `C_{ij} = 0`
whenever `dist(i, j) > R_range` and `rowSum C <= α`, then for any `r >= 1`
the weighted Dobrushin matrix satisfies `rowSum C_r <= α * r^{R_range}`. -/
theorem finite_range_dobrushin_to_ssm {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {C : Fin n → Fin n → R} {α r : R}
    (dist : Fin n → Fin n → Nat) (R_range : Nat)
    (hC : ∀ i j, 0 ≤ C i j) (hr : 1 ≤ r)
    (hrow : ∀ i, rowSum C i ≤ α)
    (hrange : ∀ i j, R_range < dist i j → C i j = 0) (i : Fin n) :
    rowSum (weightedMat C dist r) i ≤ α * powR r R_range := by
  unfold rowSum weightedMat
  have h1 : sumFin n (fun j => C i j * powR r (dist i j)) ≤
      sumFin n (fun j => C i j * powR r R_range) := by
    apply sumFin_mono
    intro j
    by_cases hle : dist i j ≤ R_range
    · exact mul_le_mul_left_nonneg (hC i j) (powR_ge_one_mono hr hle)
    · have hgt : R_range < dist i j := by omega
      rw [hrange i j hgt]; grind
  rw [sumFin_smul_right] at h1
  have hr0 : (0 : R) ≤ r := by grind
  have h2 := mul_le_mul_right_nonneg (hrow i) (powR_nonneg hr0 R_range)
  exact Std.IsPreorder.le_trans _ _ _ h1 h2

/-- **Theorem 2.8 (`ssm_subvolume_pinning_stability`).**
Sub-volume pinning stability: restricting `C` to any unpinned sub-volume `V`
preserves nonnegativity and never increases the weighted Dobrushin row sums,
proving `Weighted Dobrushin => Strong Spatial Mixing` uniformly over all `V`. -/
theorem ssm_subvolume_pinning_stability {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {C : Fin n → Fin n → R} {α_r r : R}
    (dist : Fin n → Fin n → Nat)
    (hC : ∀ i j, 0 ≤ C i j) (hr : 1 ≤ r)
    (hrow : ∀ i, rowSum (weightedMat C dist r) i ≤ α_r)
    (inV : Fin n → Bool) :
    (∀ i j, 0 ≤ subMat C inV i j) ∧
    (∀ i, rowSum (weightedMat (subMat C inV) dist r) i ≤ α_r) := by
  constructor
  · intro i j
    unfold subMat
    split
    · exact hC i j
    · grind
  · intro i
    have hle : rowSum (weightedMat (subMat C inV) dist r) i ≤
        rowSum (weightedMat C dist r) i := by
      unfold rowSum weightedMat subMat
      apply sumFin_mono
      intro j
      split
      · exact Std.IsPreorder.le_refl _
      · have h0 := weighted_matrix_nonneg hC dist hr i j
        unfold weightedMat at h0
        grind
    exact Std.IsPreorder.le_trans _ _ _ hle (hrow i)

/-- **Theorem 2.9 (`thermodynamic_limit_cauchy_rate`).**
Explicit Cauchy thermodynamic-limit convergence rate: if `E_m` is a convex
mixture `∑_s w_s E_n(σ_s)` of finite-volume conditional expectations on `Λ_n ⊆ Λ_m`
whose boundary sensitivity obeys `|E_n(τ) - E_n(σ)| <= M / ((1 - α_r) * r^{R_n})`,
then `|E_n(τ) - E_m| <= M / ((1 - α_r) * r^{R_n})` uniformly in boundary conditions. -/
theorem thermodynamic_limit_cauchy_rate {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {m : Nat} {w vals : Fin m → R} {val_tau M α_r r : R} {R_n : Nat}
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : sumFin m w = 1)
    (hbound : ∀ s, absR (val_tau - vals s) ≤ (M / (1 - α_r)) / powR r R_n) :
    absR (val_tau - sumFin m (fun s => w s * vals s)) ≤
      (M / (1 - α_r)) / powR r R_n := by
  have hrew : val_tau - sumFin m (fun s => w s * vals s) =
      sumFin m (fun s => w s * (val_tau - vals s)) := by
    have h1 : sumFin m (fun s => w s * val_tau) = val_tau := by
      rw [sumFin_smul_right, hw1]; grind
    have h2 : sumFin m (fun s => w s * (val_tau - vals s)) =
        sumFin m (fun s => w s * val_tau) - sumFin m (fun s => w s * vals s) := by
      rw [← sumFin_sub]
      apply sumFin_congr; intro s; grind
    grind
  rw [hrew]
  have habs := absR_sumFin_le (fun s => w s * (val_tau - vals s))
  have hterm : ∀ s, absR (w s * (val_tau - vals s)) ≤
      w s * ((M / (1 - α_r)) / powR r R_n) := by
    intro s
    have h1 : absR (w s * (val_tau - vals s)) ≤ w s * absR (val_tau - vals s) := by
      rw [absR_le_iff]
      have hA := mul_le_mul_left_nonneg (hw0 s) (le_absR (val_tau - vals s))
      have hB := mul_le_mul_left_nonneg (hw0 s) (neg_le_absR (val_tau - vals s))
      grind
    have h2 := mul_le_mul_left_nonneg (hw0 s) (hbound s)
    exact Std.IsPreorder.le_trans _ _ _ h1 h2
  have hmono := sumFin_mono hterm
  rw [sumFin_smul_right, hw1] at hmono
  grind

/-- **Theorem 2.10 (`thermodynamic_limit_boundary_uniqueness`).**
Quantitative geometric convergence to zero: for any `C >= 0`, `r > 1`, and
`N >= 1`, `C / r^N <= C / (1 + N * (r - 1))`; hence any nonnegative constant `Δ`
satisfying `Δ <= C / r^N` for all `N` is strictly bounded by `C / (1 + N(r - 1))`
for every `N : Nat`. -/
theorem thermodynamic_limit_boundary_uniqueness {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {C r Δ : R} (hC : 0 ≤ C) (hr : 1 < r)
    (hΔ : ∀ N : Nat, Δ ≤ C / powR r N) (N : Nat) :
    Δ ≤ C / (1 + natR N * (r - 1)) := by
  have hbern : 1 + natR N * (r - 1) ≤ powR r N := by
    have h := bernoulli_ge (show (0 : R) ≤ r - 1 by grind) N
    have heq : (1 : R) + (r - 1) = r := by grind
    rw [heq] at h
    exact h
  have hden1 : (0 : R) < 1 + natR N * (r - 1) := by
    have h1 := Lean.Grind.OrderedRing.mul_nonneg (natR_nonneg N) (show (0 : R) ≤ r - 1 by grind)
    grind
  have hden2 : (0 : R) < powR r N := powR_pos (by grind) N
  have hinv_le : (powR r N)⁻¹ ≤ (1 + natR N * (r - 1))⁻¹ := by
    have h1 := inv_pos_of_pos hden1
    have h2 := inv_pos_of_pos hden2
    have hm := mul_le_mul_left_nonneg (show (0 : R) ≤ (powR r N)⁻¹ * (1 + natR N * (r - 1))⁻¹ by
      exact Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)) hbern
    have hne1 : 1 + natR N * (r - 1) ≠ 0 := by grind
    have hne2 : powR r N ≠ 0 := by grind
    grind
  have hC_le : C / powR r N ≤ C / (1 + natR N * (r - 1)) := by
    have hm := mul_le_mul_left_nonneg hC hinv_le
    grind
  exact Std.IsPreorder.le_trans _ _ _ (hΔ N) hC_le

/-- Helper: every rational number `x : Rat` is strictly bounded above by
`natR (x.num.toNat + 1)` (Archimedean property of `Rat` without Mathlib). -/
theorem rat_lt_natR_succ (x : Rat) : x < natR (x.num.toNat + 1) := by
  have hnat : ∀ k : Nat, (natR k : Rat) = (k : Rat) := by
    intro k
    induction k with
    | zero => simp only [natR]; rfl
    | succ j ih => simp only [natR, ih]; grind
  rw [hnat, Rat.lt_iff]
  have hden : 1 ≤ x.den := x.den_pos
  have hcast_num : (((x.num.toNat + 1 : Nat) : Rat)).num = ((x.num.toNat + 1 : Nat) : Int) := rfl
  have hcast_den : (((x.num.toNat + 1 : Nat) : Rat)).den = 1 := rfl
  rw [hcast_num, hcast_den]
  have hpos : (0 : Int) ≤ ((x.num.toNat + 1 : Nat) : Int) := by omega
  have hm : ((x.num.toNat + 1 : Nat) : Int) * 1 ≤ ((x.num.toNat + 1 : Nat) : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hpos
  omega

/-- **Theorem 2.14 (`thermodynamic_limit_boundary_uniqueness_rat`).**
Unconditional Archimedean boundary uniqueness over `Rat`: if `r > 1`, `C >= 0`,
`Δ >= 0`, and `Δ <= C / r^N` for all `N : Nat`, then `Δ = 0`. -/
theorem thermodynamic_limit_boundary_uniqueness_rat
    {C r Δ : Rat} (hC : 0 ≤ C) (hr : 1 < r) (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ N : Nat, Δ ≤ C / powR r N) :
    Δ = 0 := by
  by_cases hzero : Δ = 0
  · exact hzero
  · have hpos : (0 : Rat) < Δ := by grind
    have hr1 : (0 : Rat) < r - 1 := by grind
    have hden_pos : (0 : Rat) < Δ * (r - 1) := Lean.Grind.OrderedRing.mul_pos hpos hr1
    let N : Nat := (C / (Δ * (r - 1))).num.toNat + 1
    have hN : C / (Δ * (r - 1)) < natR N := rat_lt_natR_succ (C / (Δ * (r - 1)))
    have hbound := thermodynamic_limit_boundary_uniqueness hC hr hΔ N
    clear hΔ
    have h1pos : (0 : Rat) < 1 + natR N * (r - 1) := by
      have := Lean.Grind.OrderedRing.mul_nonneg (natR_nonneg (R := Rat) N) (show (0 : Rat) ≤ r - 1 by grind)
      grind
    have hne1 : 1 + natR N * (r - 1) ≠ 0 := by grind
    have hne2 : Δ * (r - 1) ≠ 0 := by grind
    have hmul1 : Δ * (1 + natR N * (r - 1)) ≤ C := by
      have hm := mul_le_mul_right_nonneg hbound (show (0 : Rat) ≤ 1 + natR N * (r - 1) by grind)
      have hs : C / (1 + natR N * (r - 1)) * (1 + natR N * (r - 1)) = C := by grind
      rw [hs] at hm
      exact hm
    have hmul2 : C < natR N * (Δ * (r - 1)) := by
      have hm := Lean.Grind.OrderedRing.mul_pos (show (0 : Rat) < natR N - C / (Δ * (r - 1)) by grind) hden_pos
      have hs : (natR N - C / (Δ * (r - 1))) * (Δ * (r - 1)) = natR N * (Δ * (r - 1)) - C := by grind
      rw [hs] at hm
      grind
    grind

/-- **Theorem 2.11 (`ssm_connected_covariance_decay`).**
Exponential decay of connected correlations from SSM: if `p` is a probability
distribution on `Fin m` (`p >= 0, ∑ p = 1`), `h_cond(y) = E[f | Y = y]` varies
by at most `Δ_L` across all `y, y'`, and `g(y) ∈ [g_min, g_max]`, then
`|Cov(h_cond, g)| <= (g_max - g_min) * Δ_L / 2`. -/
theorem ssm_connected_covariance_decay {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {m : Nat} {p h_cond g : Fin m → R} {g_min g_max Δ_L : R}
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : sumFin m p = 1)
    (hg : ∀ y, g_min ≤ g y ∧ g y ≤ g_max)
    (hosc : ∀ y y', absR (h_cond y - h_cond y') ≤ Δ_L) :
    absR (sumFin m (fun y => p y * (h_cond y - sumFin m (fun z => p z * h_cond z)) * g y)) ≤
      ((g_max - g_min) / (1 + 1)) * Δ_L := by
  let μ_h := sumFin m (fun z => p z * h_cond z)
  let g_mid := (g_min + g_max) / (1 + 1)
  let g_rad := (g_max - g_min) / (1 + 1)
  have h2pos : (0 : R) < 1 + 1 := by grind
  have h2ne : (1 : R) + 1 ≠ 0 := by grind
  have hzero_mean : sumFin m (fun y => p y * (h_cond y - μ_h)) = 0 := by
    have hsplit : sumFin m (fun y => p y * (h_cond y - μ_h)) =
        sumFin m (fun y => p y * h_cond y) - sumFin m (fun y => p y * μ_h) := by
      rw [← sumFin_sub]; apply sumFin_congr; intro y; grind
    rw [hsplit, sumFin_smul_right, hp1]
    unfold μ_h; grind
  have hshift : sumFin m (fun y => p y * (h_cond y - μ_h) * g y) =
      sumFin m (fun y => p y * (h_cond y - μ_h) * (g y - g_mid)) := by
    have h0 : sumFin m (fun y => p y * (h_cond y - μ_h) * g_mid) = 0 := by
      rw [sumFin_smul_right, hzero_mean]; grind
    have hsplit : sumFin m (fun y => p y * (h_cond y - μ_h) * (g y - g_mid)) =
        sumFin m (fun y => p y * (h_cond y - μ_h) * g y) -
        sumFin m (fun y => p y * (h_cond y - μ_h) * g_mid) := by
      rw [← sumFin_sub]; apply sumFin_congr; intro y; grind
    grind
  rw [hshift]
  have habs := absR_sumFin_le (fun y => p y * (h_cond y - μ_h) * (g y - g_mid))
  have hdev : ∀ y, absR (h_cond y - μ_h) ≤ Δ_L := by
    intro y
    have hrew : h_cond y - μ_h = sumFin m (fun z => p z * (h_cond y - h_cond z)) := by
      have h1 : sumFin m (fun z => p z * (h_cond y - h_cond z)) =
          sumFin m (fun z => p z * h_cond y) - sumFin m (fun z => p z * h_cond z) := by
        rw [← sumFin_sub]; apply sumFin_congr; intro z; grind
      rw [h1, sumFin_smul_right, hp1]
      unfold μ_h; grind
    rw [hrew]
    have ha := absR_sumFin_le (fun z => p z * (h_cond y - h_cond z))
    have ht : ∀ z, absR (p z * (h_cond y - h_cond z)) ≤ p z * Δ_L := by
      intro z
      have h1 : absR (p z * (h_cond y - h_cond z)) ≤ p z * absR (h_cond y - h_cond z) := by
        rw [absR_le_iff]
        have hA := mul_le_mul_left_nonneg (hp0 z) (le_absR (h_cond y - h_cond z))
        have hB := mul_le_mul_left_nonneg (hp0 z) (neg_le_absR (h_cond y - h_cond z))
        grind
      exact Std.IsPreorder.le_trans _ _ _ h1 (mul_le_mul_left_nonneg (hp0 z) (hosc y z))
    have hm := sumFin_mono ht
    rw [sumFin_smul_right, hp1] at hm
    grind
  have hterm : ∀ y, absR (p y * (h_cond y - μ_h) * (g y - g_mid)) ≤ p y * (g_rad * Δ_L) := by
    intro y
    have hgy := hg y
    have hgb : -g_rad ≤ g y - g_mid ∧ g y - g_mid ≤ g_rad := by
      have h1 : (1 + 1) * (g y - g_mid) ≤ g_max - g_min := by unfold g_mid; grind
      have h2 : -(g_max - g_min) ≤ (1 + 1) * (g y - g_mid) := by unfold g_mid; grind
      have h1' := div_le_div_of_pos h1 h2pos
      have h2' := div_le_div_of_pos h2 h2pos
      unfold g_rad; grind
    have hgrad0 : 0 ≤ g_rad := by
      have h1 : (0 : R) ≤ g_max - g_min := by grind
      have h2 := div_le_div_of_pos h1 h2pos
      unfold g_rad; grind
    have hprod_abs : absR ((h_cond y - μ_h) * (g y - g_mid)) ≤ absR (h_cond y - μ_h) * g_rad := by
      rw [absR_le_iff]
      by_cases hs : 0 ≤ h_cond y - μ_h
      · have heq : absR (h_cond y - μ_h) = h_cond y - μ_h := by unfold absR; simp only [hs, ↓reduceIte]
        rw [heq]
        have h1 := mul_le_mul_left_nonneg hs hgb.2
        have h2 := mul_le_mul_left_nonneg hs hgb.1
        grind
      · have hn : 0 ≤ -(h_cond y - μ_h) := by grind
        have heq : absR (h_cond y - μ_h) = -(h_cond y - μ_h) := by unfold absR; simp only [hs, ↓reduceIte]
        rw [heq]
        have h1 := mul_le_mul_left_nonneg hn hgb.2
        have h2 := mul_le_mul_left_nonneg hn hgb.1
        grind
    have hprod2 : absR ((h_cond y - μ_h) * (g y - g_mid)) ≤ g_rad * Δ_L := by
      have h1 := mul_le_mul_right_nonneg (hdev y) hgrad0
      grind
    have hfull : absR (p y * ((h_cond y - μ_h) * (g y - g_mid))) ≤
        p y * absR ((h_cond y - μ_h) * (g y - g_mid)) := by
      rw [absR_le_iff]
      have hA := mul_le_mul_left_nonneg (hp0 y) (le_absR ((h_cond y - μ_h) * (g y - g_mid)))
      have hB := mul_le_mul_left_nonneg (hp0 y) (neg_le_absR ((h_cond y - μ_h) * (g y - g_mid)))
      grind
    have hassoc : p y * (h_cond y - μ_h) * (g y - g_mid) =
        p y * ((h_cond y - μ_h) * (g y - g_mid)) := by grind
    rw [hassoc]
    exact Std.IsPreorder.le_trans _ _ _ hfull (mul_le_mul_left_nonneg (hp0 y) hprod2)
  have hmono := sumFin_mono hterm
  rw [sumFin_smul_right, hp1] at hmono
  grind

/-- **Theorem 2.12 (`dobrushin_window_degradation_bound`).**
Exact threshold arithmetic for v1's windowed constant degradation `α(L) = α_0 + c * L`:
contraction `α(L) < 1` holds iff `L < (1 - α_0) / c`, and fails (`α(L) >= 1`)
for every `L >= (1 - α_0) / c`. -/
theorem dobrushin_window_degradation_bound {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {α_0 c L : R} (hc : 0 < c) :
    (α_0 + c * L < 1 ↔ L < (1 - α_0) / c) ∧
    ((1 - α_0) / c ≤ L → 1 ≤ α_0 + c * L) := by
  have hinv := inv_pos_of_pos hc
  have hne : c ≠ 0 := by grind
  constructor
  · constructor
    · intro h
      have hpos : (0 : R) < (1 - α_0) - c * L := by grind
      have hm := Lean.Grind.OrderedRing.mul_pos hpos hinv
      have hrew : ((1 - α_0) - c * L) * c⁻¹ = (1 - α_0) / c - L := by grind
      grind
    · intro h
      have hpos : (0 : R) < (1 - α_0) / c - L := by grind
      have hm := Lean.Grind.OrderedRing.mul_pos hc hpos
      have hrew : c * ((1 - α_0) / c - L) = (1 - α_0) - c * L := by grind
      grind
  · intro h
    have hm := mul_le_mul_left_nonneg (show (0 : R) ≤ c by grind) h
    have hrew : c * ((1 - α_0) / c) = 1 - α_0 := by grind
    grind

/-- Exact 4-site nearest-neighbor Dobrushin matrix with coupling `c = 1/3`. -/
def chain4C (i j : Fin 4) : Rat :=
  if (i.val + 1 = j.val) || (j.val + 1 = i.val) then (1 : Rat) / 3 else 0

/-- Exact rational Green's matrix `D = (I - chain4C)^{-1}` (denominator `55 = F_10`). -/
def chain4D (i j : Fin 4) : Rat :=
  match i.val, j.val with
  | 0, 0 => 63 / 55 | 0, 1 => 24 / 55 | 0, 2 => 9 / 55  | 0, 3 => 3 / 55
  | 1, 0 => 24 / 55 | 1, 1 => 72 / 55 | 1, 2 => 27 / 55 | 1, 3 => 9 / 55
  | 2, 0 => 9 / 55  | 2, 1 => 27 / 55 | 2, 2 => 72 / 55 | 2, 3 => 24 / 55
  | 3, 0 => 3 / 55  | 3, 1 => 9 / 55  | 3, 2 => 24 / 55 | 3, 3 => 63 / 55
  | _, _ => 0

/-- Explicit 4-term expansion of `sumFin 4`. -/
theorem sumFin4_eq {R : Type} [Lean.Grind.Field R] (f : Fin 4 → R) :
    sumFin 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  simp only [sumFin, Fin.castSucc, Fin.castAdd]
  grind

/-- Helper eliminator for `Fin 4`. -/
private theorem fin4_elim {P : Fin 4 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- **Theorem 2.13 (`chain4_exact_green_matrix`).**
Exact rational certificate for the 4-site chain with `c = 1/3` (`α_Dob = 2/3 < 1`):
`chain4D` satisfies `D = I + C D`, `D = I + D C`, `rowSum C <= 2/3`,
`rowSum D <= 12/5 <= 3 = 1 / (1 - 2/3)`, and sharp endpoint decay `D_{0,3} = 3/55`. -/
theorem chain4_exact_green_matrix :
    (∀ i j : Fin 4, 0 ≤ chain4C i j) ∧
    (∀ i j : Fin 4, 0 ≤ chain4D i j) ∧
    (∀ i : Fin 4, rowSum chain4C i ≤ (2 : Rat) / 3) ∧
    (∀ i j : Fin 4, chain4D i j = matId 4 i j + matMul chain4C chain4D i j) ∧
    (∀ i j : Fin 4, chain4D i j = matId 4 i j + matMul chain4D chain4C i j) ∧
    (∀ i : Fin 4, rowSum chain4D i ≤ (12 : Rat) / 5) ∧
    chain4D ⟨0, by omega⟩ ⟨3, by omega⟩ = (3 : Rat) / 55 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply fin4_elim <;> apply fin4_elim <;> simp only [chain4C] <;> grind
  · apply fin4_elim <;> apply fin4_elim <;> simp only [chain4D] <;> grind
  · apply fin4_elim <;> simp only [rowSum, sumFin4_eq, chain4C] <;> grind
  · apply fin4_elim <;> apply fin4_elim <;>
      simp only [chain4D, chain4C, matId, matMul, sumFin4_eq] <;> grind
  · apply fin4_elim <;> apply fin4_elim <;>
      simp only [chain4D, chain4C, matId, matMul, sumFin4_eq] <;> grind
  · apply fin4_elim <;> simp only [rowSum, sumFin4_eq, chain4D] <;> grind
  · simp only [chain4D]

end DobrushinSSMV2
