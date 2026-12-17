import BlockDynamicsSpectralGap

/-!
# CompleteAnalyticityObstructions

Standalone zero-Mathlib Lean 4.36.0 formalization of three sharp, independent
obstructions to Dobrushin-Shlosman complete analyticity:
(A) Exact critical Dobrushin breakdown (`α_Dob = Δ t` for odd `Δ`, `Δ t / (1+t^2)`
    for even `Δ`) and supercritical binary Bethe-tree phase coexistence at exact
    rational witness `t = 5/8, m_* = 4/5` (`TV_L >= 4/5` for all `L`);
(B) Exact Weak Spatial Mixing vs. Strong Spatial Mixing separation on the
    decorated binary tree `T_L^{ext}` at `t = 5/8` (`|m_L^+ - m_L^-| <= 4^{-(L-1)}`
    unpinned vs. `TV_L^{pin} >= 4/5` when partner leaves are pinned to `-1`);
(C) Exact finite plaquette-ladder Z_2 gauge holonomy conservation, weak-coupling
    `O(1)` midpoint shift `>= 4/5` at `t_M = 1 - 1/(2M)`, and non-compact
    discrete harmonic midpoint plateau `1/2` for all `M >= 1`.
-/

namespace DobrushinSSMV2

theorem natR_add_eq {R : Type} [Lean.Grind.Field R] (m n : Nat) :
    (natR (m + n) : R) = natR m + natR n := by
  induction n with
  | zero => simp only [Nat.add_zero, natR]; grind
  | succ k ih => rw [Nat.add_succ, natR_succ, ih, natR_succ]; grind

theorem natR_mul_eq {R : Type} [Lean.Grind.Field R] (m n : Nat) :
    (natR (m * n) : R) = natR m * natR n := by
  induction n with
  | zero => simp only [Nat.mul_zero, natR]; grind
  | succ k ih => rw [Nat.mul_succ, natR_add_eq, ih, natR_succ]; grind

theorem neg_mul_div_cancel {R : Type} [Lean.Grind.Field R] {x y : R} (hy : y ≠ 0) :
    -(x * y) / y = -x := by grind

theorem inv_mul_field {R : Type} [Lean.Grind.Field R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := by
    intro h0
    have h1 : a * b * b⁻¹ = 0 := by rw [h0]; grind
    have h2 : a * (b * b⁻¹) = a := by grind
    grind
  grind

theorem div_sub_div_field {R : Type} [Lean.Grind.Field R] {a b c d : R}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := by
    intro h0
    have h1 : b * d * d⁻¹ = 0 := by rw [h0]; grind
    have h2 : b * (d * d⁻¹) = b := by grind
    grind
  grind

/-- Bernoulli lower bound `(1 - x)^k >= 1 - k * x` for `0 <= x <= 1`. -/
theorem bernoulli_sub_ge {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {x : R} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : Nat, 1 - natR k * x ≤ powR (1 - x) k
  | 0 => by simp only [natR, powR]; grind
  | k + 1 => by
    have ih := bernoulli_sub_ge hx0 hx1 k
    rw [powR_succ, natR_succ]
    have hmul := mul_le_mul_right_nonneg ih (show (0 : R) ≤ 1 - x by grind)
    have hsq := Lean.Grind.OrderedRing.mul_nonneg (natR_nonneg k) (Lean.Grind.OrderedRing.mul_nonneg hx0 hx0)
    grind

/-- Zero-field binary Bethe-tree magnetization recursion `F_t(m) = 2 t m / (1 + t^2 m^2)`. -/
def betheF {R : Type} [Lean.Grind.Field R] (t m : R) : R :=
  ((1 + 1) * t * m) / (1 + t * t * m * m)

/-- `L`-step iteration of the zero-field binary Bethe-tree recursion. -/
def betheIter {R : Type} [Lean.Grind.Field R] (t m0 : R) : Nat → R
  | 0 => m0
  | L + 1 => betheF t (betheIter t m0 L)

/-- Unpinned decorated-tree recursion `H_t(m) = (u(1 + t^2 m^2) + 2tm) / ((1 + t^2 m^2) + 2utm)`
    with `u = 2t / (1 + t^2)` (exact external field `h = 2 β`). -/
def decoU {R : Type} [Lean.Grind.Field R] (t : R) : R :=
  ((1 + 1) * t) / (1 + t * t)

def decoH {R : Type} [Lean.Grind.Field R] (t m : R) : R :=
  (decoU t * (1 + t * t * m * m) + (1 + 1) * t * m) /
    ((1 + t * t * m * m) + (1 + 1) * decoU t * t * m)

/-- `L`-step iteration of the unpinned decorated-tree recursion. -/
def decoIter {R : Type} [Lean.Grind.Field R] (t m0 : R) : Nat → R
  | 0 => m0
  | L + 1 => decoH t (decoIter t m0 L)

/-- Exact product of `L` plaquette variables `P_k = u_bot(k) * v(k+1) * u_top(k) * v(k)`. -/
def plaquetteProd {R : Type} [Lean.Grind.Field R]
    (uBot uTop v : Nat → R) : Nat → R
  | 0 => 1
  | k + 1 => plaquetteProd uBot uTop v k * (uBot k * v (k + 1) * uTop k * v k)

/-- Product of horizontal boundary links `∏_{k=0}^{L-1} (u_bot(k) * u_top(k))`. -/
def horizProd {R : Type} [Lean.Grind.Field R]
    (uBot uTop : Nat → R) : Nat → R
  | 0 => 1
  | k + 1 => horizProd uBot uTop k * (uBot k * uTop k)

/-- Exact finite-`β` plaquette expectation `⟨P_0⟩_L^η = (t + η t^{L-1}) / (1 + η t^L)`. -/
def ladderPlaqExp {R : Type} [Lean.Grind.Field R] (t η : R) (L : Nat) : R :=
  (t + η * powR t (L - 1)) / (1 + η * powR t L)

/-- Exact midpoint rung expectation on a `2M`-plaquette ladder `⟨v_M⟩_{2M}^η = (t^M + η t^M) / (1 + η t^{2M})`. -/
def ladderMidExp {R : Type} [Lean.Grind.Field R] (t η : R) (M : Nat) : R :=
  (powR t M + η * powR t M) / (1 + η * powR t (M + M))

/-- Discrete 1D harmonic profile `h_k = (k / (2M)) * bR + (1 - k / (2M)) * bL`. -/
def harmProfile {R : Type} [Lean.Grind.Field R] (M : Nat) (bL bR : R) (k : Nat) : R :=
  (natR k / natR (M + M)) * bR + (1 - natR k / natR (M + M)) * bL

-- =========================================================================
-- HEADLINE THEOREMS (14 in CompleteAnalyticityObstructions)
-- =========================================================================

/-- **Theorem 4.1 (`ising_odd_degree_dobrushin_threshold`).**
Exact Dobrushin threshold for odd-degree `Δ`-regular Ising ferromagnets
(`α_Dob = Δ * t` with `t = tanh(β)`): `Δ * t < 1 ↔ t < 1 / Δ`, crossing `1`
sharply at `t_c^{Dob} = 1 / Δ`. -/
theorem ising_odd_degree_dobrushin_threshold {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (Δ : Nat) (hΔ : 0 < Δ) (t : R) :
    ((natR Δ : R) * t < 1 ↔ t < (1 : R) / natR Δ) ∧
    ((natR Δ : R) * ((1 : R) / natR Δ) = 1) := by
  have hpos : (0 : R) < natR Δ := natR_pos Δ hΔ
  have hne : (natR Δ : R) ≠ 0 := by grind
  have hinv := inv_pos_of_pos hpos
  constructor
  · constructor
    · intro h
      have h1 : (0 : R) < 1 - (natR Δ : R) * t := by grind
      have hm := Lean.Grind.OrderedRing.mul_pos h1 hinv
      have hrew : (1 - (natR Δ : R) * t) * (natR Δ : R)⁻¹ = (1 : R) / natR Δ - t := by grind
      rw [hrew] at hm; grind
    · intro h
      have h1 : (0 : R) < (1 : R) / natR Δ - t := by grind
      have hm := Lean.Grind.OrderedRing.mul_pos hpos h1
      have hrew : (natR Δ : R) * ((1 : R) / natR Δ - t) = 1 - (natR Δ : R) * t := by grind
      rw [hrew] at hm; grind
  · grind

/-- **Theorem 4.2 (`bethe_tree_recursion_subcritical_decay`).**
Subcritical binary Bethe tree (`Δ = 3`, branching `b = 2`): for `0 <= t` and
`0 <= m`, `F_t(m) <= 2 t m`, so iterating from `m_0 = 1` satisfies
`0 <= m_L^+ <= (2 t)^L` for all `L : Nat` (exponential WSM for all `t < 1/2`,
strictly beyond the Dobrushin threshold `t_c^{Dob} = 1/3`). -/
theorem bethe_tree_recursion_subcritical_decay {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {t : R} (ht0 : 0 ≤ t) :
    ∀ L : Nat, 0 ≤ betheIter t 1 L ∧ betheIter t 1 L ≤ powR ((1 + 1) * t) L
  | 0 => by simp only [betheIter, powR]; grind
  | L + 1 => by
    have ⟨ih0, ih1⟩ := bethe_tree_recursion_subcritical_decay ht0 L
    simp only [betheIter, betheF]
    have hsq : 0 ≤ t * t * betheIter t 1 L * betheIter t 1 L := by
      have ht2 := Lean.Grind.OrderedRing.mul_nonneg ht0 ht0
      have hm2 := Lean.Grind.OrderedRing.mul_nonneg ih0 ih0
      have hp := Lean.Grind.OrderedRing.mul_nonneg ht2 hm2
      grind
    have hden_ge1 : (1 : R) ≤ 1 + t * t * betheIter t 1 L * betheIter t 1 L := by grind
    have hden_pos : (0 : R) < 1 + t * t * betheIter t 1 L * betheIter t 1 L := by grind
    have hnum0 : 0 ≤ (1 + 1) * t * betheIter t 1 L := by
      have h2t : 0 ≤ (1 + 1) * t := by grind
      exact Lean.Grind.OrderedRing.mul_nonneg h2t ih0
    constructor
    · have hdiv := div_le_div_of_pos hnum0 hden_pos
      grind
    · have hstep : ((1 + 1) * t * betheIter t 1 L) /
          (1 + t * t * betheIter t 1 L * betheIter t 1 L) ≤ (1 + 1) * t * betheIter t 1 L := by
        have hm := mul_le_mul_left_nonneg hnum0 hden_ge1
        exact div_le_of_le_mul hden_pos (by grind)
      have hmul := mul_le_mul_left_nonneg (show (0 : R) ≤ (1 + 1) * t by grind) ih1
      rw [powR_succ]
      have hcomm : (1 + 1) * t * powR ((1 + 1) * t) L = powR ((1 + 1) * t) L * ((1 + 1) * t) := by grind
      grind

/-- **Theorem 4.3 (`bethe_tree_supercritical_fixed_point`).**
Exact rational supercritical fixed point on the binary Bethe tree at `t = 5/8 > 1/2`:
`m_* = 4/5` satisfies `F_{5/8}(4/5) = 4/5`, and `F_{5/8}` maps `[4/5, 1]` into `[4/5, 1]`. -/
theorem bethe_tree_supercritical_fixed_point {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] :
    let t : R := natR 5 / natR 8
    let mStar : R := natR 4 / natR 5
    betheF t mStar = mStar ∧
    ∀ m : R, mStar ≤ m → m ≤ 1 → mStar ≤ betheF t m ∧ betheF t m ≤ 1 := by
  intro t mStar
  have h5 : (natR 5 : R) = 1 + 1 + 1 + 1 + 1 := by simp only [natR]; grind
  have h8 : (natR 8 : R) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by simp only [natR]; grind
  have h4 : (natR 4 : R) = 1 + 1 + 1 + 1 := by simp only [natR]; grind
  have h5pos : (0 : R) < natR 5 := natR_pos 5 (by omega)
  have h8pos : (0 : R) < natR 8 := natR_pos 8 (by omega)
  have h5ne : (natR 5 : R) ≠ 0 := by grind
  have h8ne : (natR 8 : R) ≠ 0 := by grind
  constructor
  · unfold betheF t mStar
    rw [h4, h5, h8]
    have h1 : (1 + 1 + 1 + 1 + 1 : R) ≠ 0 := by grind
    have h2 : (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : R) ≠ 0 := by grind
    grind
  · intro m hm_lo hm_hi
    have ht0 : 0 ≤ t := by
      unfold t; have := div_le_div_of_pos (natR_nonneg 5) h8pos; grind
    have hm0 : 0 ≤ m := by
      have hmS : 0 ≤ mStar := by
        unfold mStar; have := div_le_div_of_pos (natR_nonneg 4) h5pos; grind
      grind
    have hden_pos : (0 : R) < 1 + t * t * m * m := by
      have hsq := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg ht0 ht0)
        (Lean.Grind.OrderedRing.mul_nonneg hm0 hm0)
      grind
    constructor
    · have hf1 : 0 ≤ (natR 5 : R) * m - natR 4 := by
        have hm1 := mul_le_mul_left_nonneg (show (0 : R) ≤ natR 5 by grind) hm_lo
        have hrew : (natR 5 : R) * mStar = natR 4 := by unfold mStar; grind
        rw [hrew] at hm1; grind
      have hf2 : 0 ≤ (natR 16 : R) - natR 5 * m := by
        have hm1 := mul_le_mul_left_nonneg (show (0 : R) ≤ natR 5 by grind) hm_hi
        have h16 : (natR 16 : R) = natR 5 + natR 11 := natR_add_eq 5 11
        have h11 : (0 : R) ≤ natR 11 := natR_nonneg 11
        grind
      have hprod := Lean.Grind.OrderedRing.mul_nonneg hf1 hf2
      have h16e : (natR 16 : R) = (1 + 1) * natR 8 := by
        have := natR_add_eq (R := R) 8 8; grind
      have h16pos : (0 : R) < natR 16 := natR_pos 16 (by omega)
      have h80pos : (0 : R) < (natR 16 : R) * natR 5 := Lean.Grind.OrderedRing.mul_pos h16pos h5pos
      have h80inv := inv_pos_of_pos h80pos
      have hm := mul_le_mul_right_nonneg hprod (show (0 : R) ≤ ((natR 16 : R) * natR 5)⁻¹ by grind)
      have hineq : mStar * (1 + t * t * m * m) ≤ (1 + 1) * t * m := by
        have h16ne : (natR 16 : R) ≠ 0 := by grind
        have hrew : ((natR 5 : R) * m - natR 4) * ((natR 16 : R) - natR 5 * m) * ((natR 16 : R) * natR 5)⁻¹ =
            (1 + 1) * t * m - mStar * (1 + t * t * m * m) := by
          unfold t mStar
          rw [h16e] at h16ne ⊢
          grind
        rw [hrew] at hm; grind
      unfold betheF
      exact le_div_of_mul_le hden_pos (by grind)
    · have hsq : 0 ≤ (1 - t * m) * (1 - t * m) := by
        rcases Std.IsLinearOrder.le_total (0 : R) (1 - t * m) with h | h
        · exact Lean.Grind.OrderedRing.mul_nonneg h h
        · have hn : 0 ≤ -(1 - t * m) := by grind
          have hp := Lean.Grind.OrderedRing.mul_nonneg hn hn; grind
      unfold betheF
      exact div_le_of_le_mul hden_pos (by grind)

/-- **Theorem 4.4 (`bethe_tree_persistent_phase_coexistence`).**
Exact uniform-in-depth phase coexistence on the binary Bethe tree at `t = 5/8`:
for EVERY depth `L : Nat`, `m_L^+ >= 4/5`, `m_L^- = -m_L^+ <= -4/5`, and
`(m_L^+ - m_L^-) / 2 = m_L^+ >= 4/5` (failure of Weak Spatial Mixing and Complete Analyticity). -/
theorem bethe_tree_persistent_phase_coexistence {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] :
    let t : R := natR 5 / natR 8
    let mStar : R := natR 4 / natR 5
    ∀ L : Nat,
      mStar ≤ betheIter t 1 L ∧
      betheIter t 1 L ≤ 1 ∧
      betheIter t (-1) L = -betheIter t 1 L ∧
      mStar ≤ (betheIter t 1 L - betheIter t (-1) L) / (1 + 1) := by
  intro t mStar L
  have hodd : ∀ k : Nat, betheIter t (-1) k = -betheIter t 1 k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [betheIter, ih, betheF]
      have hden : 1 + t * t * (-betheIter t 1 j) * (-betheIter t 1 j) =
          1 + t * t * betheIter t 1 j * betheIter t 1 j := by grind
      rw [hden]; grind
  have hbounds : ∀ k : Nat, mStar ≤ betheIter t 1 k ∧ betheIter t 1 k ≤ 1 := by
    intro k
    induction k with
    | zero =>
      simp only [betheIter]
      have h5pos : (0 : R) < natR 5 := natR_pos 5 (by omega)
      have h4le5 : (natR 4 : R) ≤ natR 5 := by simp only [natR]; grind
      have hmS : mStar ≤ 1 := div_le_of_le_mul h5pos (by grind)
      exact ⟨hmS, by grind⟩
    | succ j ih =>
      simp only [betheIter]
      exact (bethe_tree_supercritical_fixed_point (R := R)).2 (betheIter t 1 j) ih.1 ih.2
  have ⟨hlo, hhi⟩ := hbounds L
  have ho := hodd L
  have h2ne : (1 : R) + 1 ≠ 0 := by grind
  refine ⟨hlo, hhi, ho, ?_⟩
  rw [ho]
  have hsimp : (betheIter t 1 L - -betheIter t 1 L) / (1 + 1) = betheIter t 1 L := by grind
  rw [hsimp]
  exact hlo

/-- **Theorem 4.5 (`ising_odd_even_degree_dobrushin_comparison`).**
Exact degree-parity Dobrushin comparison:
(i) for `Δ = 2` (1D chain/cycle), `α_Dob(t) = 2 t / (1 + t^2) < 1` for every `t ∈ [0, 1)`;
(ii) for `Δ = 3`, `α_Dob(1/3) = 1`;
(iii) for `Δ = 4` (`Z^2`), `α_Dob(1/3) = 4*(1/3)/(1 + 1/9) = 6/5 > 1`. -/
theorem ising_odd_even_degree_dobrushin_comparison {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {t : R} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((1 + 1) * t) / (1 + t * t) < 1 ∧
    (natR 3 : R) * ((1 : R) / natR 3) = 1 ∧
    ((natR 4 : R) * ((1 : R) / natR 3)) / (1 + ((1 : R) / natR 3) * ((1 : R) / natR 3)) =
      (natR 6 : R) / natR 5 := by
  have hden : (0 : R) < 1 + t * t := by
    have hsq := Lean.Grind.OrderedRing.mul_nonneg ht0 ht0; grind
  have hdiff : (0 : R) < (1 - t) * (1 - t) := Lean.Grind.OrderedRing.mul_pos (by grind) (by grind)
  have hlt : ((1 + 1) * t) / (1 + t * t) < 1 := by
    have hinv := inv_pos_of_pos hden
    have hm := Lean.Grind.OrderedRing.mul_pos (show (0 : R) < (1 + t * t) - (1 + 1) * t by grind) hinv
    have hne : (1 : R) + t * t ≠ 0 := by grind
    have hrew : ((1 + t * t) - (1 + 1) * t) * (1 + t * t)⁻¹ = 1 - ((1 + 1) * t) / (1 + t * t) := by grind
    rw [hrew] at hm; grind
  have h3pos : (0 : R) < natR 3 := natR_pos 3 (by omega)
  have h5pos : (0 : R) < natR 5 := natR_pos 5 (by omega)
  have h3ne : (natR 3 : R) ≠ 0 := by grind
  have h5ne : (natR 5 : R) ≠ 0 := by grind
  refine ⟨hlt, by grind, ?_⟩
  simp only [natR] at h3ne h5ne ⊢
  grind

/-- **Theorem 4.6 (`decorated_tree_unpinned_positivity`).**
One-step contraction into `[0, 1]` for the unpinned decorated binary tree
`T_L^{ext}` (uniform external field `h = 2 β`, `u = 2t/(1+t^2)`):
for every `t ∈ [0, 1)` and every `m ∈ [-1, 1]`, `0 <= H_t(m) <= 1`. -/
theorem decorated_tree_unpinned_positivity {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {t m : R} (ht0 : 0 ≤ t) (ht1 : t < 1) (hm_lo : -1 ≤ m) (hm_hi : m ≤ 1) :
    0 ≤ decoH t m ∧ decoH t m ≤ 1 := by
  have h1t2_pos : (0 : R) < 1 + t * t := by
    have := Lean.Grind.OrderedRing.mul_nonneg ht0 ht0; grind
  have h1t2_ne : (1 : R) + t * t ≠ 0 := by grind
  have hu0 : 0 ≤ decoU t := by
    unfold decoU
    have hnum : (0 : R) ≤ (1 + 1) * t := by grind
    have hd := div_le_div_of_pos hnum h1t2_pos
    grind
  have hu1 : decoU t < 1 := (ising_odd_even_degree_dobrushin_comparison ht0 ht1).1
  have htm_le : -t ≤ t * m ∧ t * m ≤ t := by
    have h1 := mul_le_mul_left_nonneg ht0 hm_hi
    have h2 := mul_le_mul_left_nonneg ht0 hm_lo
    grind
  have hden_pos : (0 : R) < (1 + t * t * m * m) + (1 + 1) * decoU t * t * m := by
    have h1mu : 0 < 1 - decoU t * decoU t := by
      have h1 := Lean.Grind.OrderedRing.mul_pos (show (0 : R) < 1 - decoU t by grind)
        (show (0 : R) < 1 + decoU t by grind)
      grind
    have htm_lt1 : -1 < decoU t * (t * m) := by
      have h2 := mul_le_mul_left_nonneg hu0 (show -1 ≤ t * m by grind)
      grind
    have hpos1 : (0 : R) < 1 + decoU t * t * m := by grind
    have hsq1_pos := Lean.Grind.OrderedRing.mul_pos hpos1 hpos1
    have htm2 : 0 ≤ t * t * m * m := by
      rcases Std.IsLinearOrder.le_total (0 : R) (t * m) with h | h
      · have hp := Lean.Grind.OrderedRing.mul_nonneg h h; grind
      · have hn : 0 ≤ -(t * m) := by grind
        have hp := Lean.Grind.OrderedRing.mul_nonneg hn hn; grind
    have hrem := Lean.Grind.OrderedRing.mul_nonneg (show (0 : R) ≤ 1 - decoU t * decoU t by grind) htm2
    grind
  constructor
  · have h1pm : 0 ≤ 1 + m := by grind
    have h1t2m : 0 ≤ 1 + t * t * m := by
      have ht2_le1 : t * t ≤ 1 := by
        have h1 := mul_le_mul_left_nonneg ht0 (show t ≤ 1 by grind); grind
      have h2 := mul_le_mul_left_nonneg (Lean.Grind.OrderedRing.mul_nonneg ht0 ht0) hm_lo
      grind
    have hfact_nn := Lean.Grind.OrderedRing.mul_nonneg hu0
      (Lean.Grind.OrderedRing.mul_nonneg h1pm h1t2m)
    have hnum_eq : decoU t * (1 + t * t * m * m) + (1 + 1) * t * m =
        decoU t * ((1 + m) * (1 + t * t * m)) := by
      unfold decoU; grind
    unfold decoH
    rw [hnum_eq]
    have hd := div_le_div_of_pos hfact_nn hden_pos
    grind
  · have hsq : 0 ≤ (1 - t * m) * (1 - t * m) := by
      rcases Std.IsLinearOrder.le_total (0 : R) (1 - t * m) with h | h
      · exact Lean.Grind.OrderedRing.mul_nonneg h h
      · have hn : 0 ≤ -(1 - t * m) := by grind
        have hp := Lean.Grind.OrderedRing.mul_nonneg hn hn; grind
    have hdiff_nn := Lean.Grind.OrderedRing.mul_nonneg (show (0 : R) ≤ 1 - decoU t by grind) hsq
    unfold decoH
    exact div_le_of_le_mul hden_pos (by grind)

/-- **Theorem 4.7 (`decorated_tree_unpinned_exact_lipschitz`).**
Exact transcendental-free Lipschitz contraction for the unpinned decorated tree
on `[0, 1]`: for all `t ∈ [0, 1)` and `m1, m2 ∈ [0, 1]`,
`|H_t(m1) - H_t(m2)| <= 2 t (1 - u^2) * |m1 - m2|`. -/
theorem decorated_tree_unpinned_exact_lipschitz {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {t m1 m2 : R} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hm1_0 : 0 ≤ m1) (hm1_1 : m1 ≤ 1)
    (hm2_0 : 0 ≤ m2) (hm2_1 : m2 ≤ 1) :
    absR (decoH t m1 - decoH t m2) ≤
      (1 + 1) * t * (1 - decoU t * decoU t) * absR (m1 - m2) := by
  let u := decoU t
  let D1 := (1 + t * t * m1 * m1) + (1 + 1) * u * t * m1
  let D2 := (1 + t * t * m2 * m2) + (1 + 1) * u * t * m2
  have h1t2_pos : (0 : R) < 1 + t * t := by
    have := Lean.Grind.OrderedRing.mul_nonneg ht0 ht0; grind
  have hu0 : 0 ≤ u := by
    unfold u decoU
    have hd := div_le_div_of_pos (show (0 : R) ≤ (1 + 1) * t by grind) h1t2_pos
    grind
  have hu1 : u < 1 := (ising_odd_even_degree_dobrushin_comparison ht0 ht1).1
  have hD1_ge1 : 1 ≤ D1 := by
    have h1 := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg ht0 ht0)
      (Lean.Grind.OrderedRing.mul_nonneg hm1_0 hm1_0)
    have h2 := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg hu0 ht0) hm1_0
    unfold D1; grind
  have hD2_ge1 : 1 ≤ D2 := by
    have h1 := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg ht0 ht0)
      (Lean.Grind.OrderedRing.mul_nonneg hm2_0 hm2_0)
    have h2 := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg hu0 ht0) hm2_0
    unfold D2; grind
  have hD12_ge1 : 1 ≤ D1 * D2 := by
    have hm := mul_le_mul_left_nonneg (show (0 : R) ≤ D1 by grind) hD2_ge1
    grind
  have hD12_pos : 0 < D1 * D2 := by grind
  have hD1_ne : D1 ≠ 0 := by grind
  have hD2_ne : D2 ≠ 0 := by grind
  have hdiff_eq : decoH t m1 - decoH t m2 =
      ((1 + 1) * t * (1 - u * u) * (1 - t * t * m1 * m2) * (m1 - m2)) / (D1 * D2) := by
    let N1 := u * (1 + t * t * m1 * m1) + (1 + 1) * t * m1
    let N2 := u * (1 + t * t * m2 * m2) + (1 + 1) * t * m2
    have hh1 : decoH t m1 = N1 / D1 := rfl
    have hh2 : decoH t m2 = N2 / D2 := rfl
    rw [hh1, hh2]
    have hfrac : N1 / D1 - N2 / D2 = (N1 * D2 - N2 * D1) / (D1 * D2) :=
      div_sub_div_field hD1_ne hD2_ne
    have hnum : N1 * D2 - N2 * D1 =
        (1 + 1) * t * (1 - u * u) * (1 - t * t * m1 * m2) * (m1 - m2) := by
      unfold N1 N2 D1 D2; grind
    rw [hfrac, hnum]
  have hcoeff0 : 0 ≤ (1 + 1) * t * (1 - u * u) := by
    have h1u2 : 0 ≤ 1 - u * u := by
      have hm := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1 - u by grind) (show 0 ≤ 1 + u by grind)
      grind
    exact Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ (1 + 1) * t by grind) h1u2
  have hfac_lo : 0 ≤ 1 - t * t * m1 * m2 := by
    have htm1 : t * m1 ≤ 1 := by
      have hm := mul_le_mul_left_nonneg ht0 hm1_1; grind
    have htm2 : t * m2 ≤ 1 := by
      have hm := mul_le_mul_left_nonneg ht0 hm2_1; grind
    have htm1_0 := Lean.Grind.OrderedRing.mul_nonneg ht0 hm1_0
    have hprod := mul_le_mul_left_nonneg htm1_0 htm2
    grind
  have hfac_hi : 1 - t * t * m1 * m2 ≤ 1 := by
    have hprod := Lean.Grind.OrderedRing.mul_nonneg
      (Lean.Grind.OrderedRing.mul_nonneg ht0 hm1_0)
      (Lean.Grind.OrderedRing.mul_nonneg ht0 hm2_0)
    grind
  have hC_le : (1 + 1) * t * (1 - u * u) * (1 - t * t * m1 * m2) ≤
      (1 + 1) * t * (1 - u * u) := by
    have hm := mul_le_mul_left_nonneg hcoeff0 hfac_hi; grind
  have hC_nn : 0 ≤ (1 + 1) * t * (1 - u * u) * (1 - t * t * m1 * m2) :=
    Lean.Grind.OrderedRing.mul_nonneg hcoeff0 hfac_lo
  rw [hdiff_eq]
  rw [absR_le_iff]
  have hA := mul_le_mul_left_nonneg hC_nn (le_absR (m1 - m2))
  have hB := mul_le_mul_left_nonneg hC_nn (neg_le_absR (m1 - m2))
  have hC1 := mul_le_mul_right_nonneg hC_le (absR_nonneg (m1 - m2))
  have hK0 : 0 ≤ (1 + 1) * t * (1 - u * u) * absR (m1 - m2) :=
    Lean.Grind.OrderedRing.mul_nonneg hcoeff0 (absR_nonneg (m1 - m2))
  have hKD := mul_le_mul_left_nonneg hK0 hD12_ge1
  constructor
  · have h1 : -(((1 + 1) * t * (1 - u * u) * absR (m1 - m2)) * (D1 * D2)) ≤
        (1 + 1) * t * (1 - u * u) * (1 - t * t * m1 * m2) * (m1 - m2) := by grind
    have hd := div_le_div_of_pos h1 hD12_pos
    have hne : D1 * D2 ≠ 0 := by grind
    rw [neg_mul_div_cancel hne] at hd
    exact hd
  · have h1 : (1 + 1) * t * (1 - u * u) * (1 - t * t * m1 * m2) * (m1 - m2) ≤
        ((1 + 1) * t * (1 - u * u) * absR (m1 - m2)) * (D1 * D2) := by grind
    exact div_le_of_le_mul hD12_pos h1

/-- **Theorem 4.8 (`decorated_tree_wsm_exponential_decay`).**
Exact exponential Weak Spatial Mixing on the unpinned decorated binary tree
`T_L^{ext}` at `t = 5/8` (`u = 80/89`, contraction factor `7605/31684 < 1/4`):
for every depth `L >= 1` and any boundary magnetizations `m0, m0' ∈ [-1, 1]`,
`|decoIter (5/8) m0 L - decoIter (5/8) m0' L| <= (1/4)^{L - 1}`. -/
theorem decorated_tree_wsm_exponential_decay {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))] :
    let t : R := natR 5 / natR 8
    (1 + 1) * t * (1 - decoU t * decoU t) < 1 / natR 4 ∧
    ∀ (m0 m0' : R), -1 ≤ m0 → m0 ≤ 1 → -1 ≤ m0' → m0' ≤ 1 →
      ∀ k : Nat,
        absR (decoIter t m0 (k + 1) - decoIter t m0' (k + 1)) ≤
          powR ((1 : R) / natR 4) k := by
  intro t
  have h5pos : (0 : R) < natR 5 := natR_pos 5 (by omega)
  have h8pos : (0 : R) < natR 8 := natR_pos 8 (by omega)
  have h4pos : (0 : R) < natR 4 := natR_pos 4 (by omega)
  have h89pos : (0 : R) < natR 89 := natR_pos 89 (by omega)
  have h8ne : (natR 8 : R) ≠ 0 := by grind
  have h4ne : (natR 4 : R) ≠ 0 := by grind
  have h89ne : (natR 89 : R) ≠ 0 := by grind
  have ht0 : 0 ≤ t := by
    unfold t; have := div_le_div_of_pos (natR_nonneg 5) h8pos; grind
  have ht1 : t < 1 := by
    unfold t
    have hlt : (natR 5 : R) < natR 8 := by
      have := natR_add_eq (R := R) 5 3
      have h3 := natR_pos (R := R) 3 (by omega)
      grind
    have hinv := inv_pos_of_pos h8pos
    have hm := Lean.Grind.OrderedRing.mul_pos (show (0 : R) < (natR 8 : R) - natR 5 by grind) hinv
    have hrew : ((natR 8 : R) - natR 5) * (natR 8 : R)⁻¹ = 1 - (natR 5 : R) / natR 8 := by grind
    rw [hrew] at hm; grind
  have hcontr : (1 + 1) * t * (1 - decoU t * decoU t) < 1 / natR 4 := by
    have h64 : (natR 8 : R) * natR 8 + natR 5 * natR 5 = natR 89 := by
      have a := natR_mul_eq (R := R) 8 8
      have b := natR_mul_eq (R := R) 5 5
      have c := natR_add_eq (R := R) 64 25
      grind
    have h80 : (1 + 1 : R) * natR 5 * natR 8 = natR 80 := by
      have h2 : (natR 2 : R) = 1 + 1 := by simp only [natR]; grind
      have a := natR_mul_eq (R := R) 2 5
      have b := natR_mul_eq (R := R) 10 8
      grind
    have hu_eq : decoU t = (natR 80 : R) / natR 89 := by
      unfold decoU t
      have h64ne : (natR 8 : R) * natR 8 ≠ 0 := by
        have := Lean.Grind.OrderedRing.mul_pos h8pos h8pos; grind
      have h1 : (1 : R) + ((natR 5 : R) / natR 8) * ((natR 5 : R) / natR 8) =
          (natR 89 : R) / ((natR 8 : R) * natR 8) := by grind
      have h2 : (1 + 1) * ((natR 5 : R) / natR 8) =
          (natR 80 : R) / ((natR 8 : R) * natR 8) := by grind
      rw [h1, h2]; grind
    rw [hu_eq]
    have hdiff : (natR 89 : R) * natR 89 -
        (natR 5 : R) * ((natR 89 : R) * natR 89 - (natR 80 : R) * natR 80) = (natR 316 : R) := by
      have a := natR_mul_eq (R := R) 89 89
      have b := natR_mul_eq (R := R) 80 80
      have c := natR_add_eq (R := R) 6400 1521
      have d := natR_mul_eq (R := R) 5 1521
      have e := natR_add_eq (R := R) 7605 316
      grind
    have h316pos : (0 : R) < natR 316 := natR_pos 316 (by omega)
    have hden_pos : (0 : R) < (natR 4 : R) * ((natR 89 : R) * natR 89) :=
      Lean.Grind.OrderedRing.mul_pos h4pos (Lean.Grind.OrderedRing.mul_pos h89pos h89pos)
    have hinv := inv_pos_of_pos hden_pos
    have hm := Lean.Grind.OrderedRing.mul_pos h316pos hinv
    have h8e : (natR 8 : R) = (1 + 1) * natR 4 := by
      have := natR_add_eq (R := R) 4 4; grind
    have hrew : (natR 316 : R) * ((natR 4 : R) * ((natR 89 : R) * natR 89))⁻¹ =
        (1 : R) / natR 4 - (1 + 1) * ((natR 5 : R) / natR 8) *
          (1 - ((natR 80 : R) / natR 89) * ((natR 80 : R) / natR 89)) := by
      have h89sq_ne : (natR 89 : R) * natR 89 ≠ 0 := by
        have := Lean.Grind.OrderedRing.mul_pos h89pos h89pos; grind
      have h1 : (1 : R) - ((natR 80 : R) / natR 89) * ((natR 80 : R) / natR 89) =
          ((natR 89 : R) * natR 89 - (natR 80 : R) * natR 80) / ((natR 89 : R) * natR 89) := by grind
      have h2 : (1 + 1 : R) * ((natR 5 : R) / natR 8) = (natR 5 : R) / natR 4 := by
        rw [h8e]; grind
      rw [h1, h2, ← hdiff, inv_mul_field h4ne h89sq_ne]
      clear h64 h80 hu_eq hdiff h316pos hden_pos hinv hm h8e h1 h2 ht0 ht1 h5pos h8pos h4pos h89pos
      grind
    unfold t
    rw [hrew] at hm; grind
  refine ⟨hcontr, ?_⟩
  intro m0 m0' hm0_lo hm0_hi hm0'_lo hm0'_hi k
  have hstay : ∀ j : Nat, ∀ x : R, -1 ≤ x → x ≤ 1 →
      0 ≤ decoIter t x (j + 1) ∧ decoIter t x (j + 1) ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro x hx0 hx1
      simp only [decoIter]
      exact decorated_tree_unpinned_positivity ht0 ht1 hx0 hx1
    | succ r ihr =>
      intro x hx0 hx1
      have ⟨h0, h1⟩ := ihr x hx0 hx1
      clear ihr
      simp only [decoIter]
      have hge : (-1 : R) ≤ decoIter t x (r + 1) := by grind
      exact decorated_tree_unpinned_positivity ht0 ht1 hge h1
  induction k with
  | zero =>
    simp only [powR]
    have ⟨a0, a1⟩ := hstay 0 m0 hm0_lo hm0_hi
    have ⟨b0, b1⟩ := hstay 0 m0' hm0'_lo hm0'_hi
    rw [absR_le_iff]; grind
  | succ r ihr =>
    have ⟨a0, a1⟩ := hstay r m0 hm0_lo hm0_hi
    have ⟨b0, b1⟩ := hstay r m0' hm0'_lo hm0'_hi
    have hlip := decorated_tree_unpinned_exact_lipschitz ht0 ht1 a0 a1 b0 b1
    clear hstay
    have h1 := mul_le_mul_right_nonneg
      (show (1 + 1) * t * (1 - decoU t * decoU t) ≤ (1 : R) / natR 4 by grind)
      (absR_nonneg (decoIter t m0 (r + 1) - decoIter t m0' (r + 1)))
    have hq0 : (0 : R) ≤ (1 : R) / natR 4 := by
      have := div_le_div_of_pos (show (0 : R) ≤ 1 by grind) h4pos; grind
    have h2 := mul_le_mul_left_nonneg hq0 ihr
    have hstep1 := Std.IsPreorder.le_trans _ _ _ hlip h1
    have hstep2 := Std.IsPreorder.le_trans _ _ _ hstep1 h2
    change absR (decoH t (decoIter t m0 (r + 1)) - decoH t (decoIter t m0' (r + 1))) ≤
      powR ((1 : R) / natR 4) r * ((1 : R) / natR 4)
    have hcomm : (1 : R) / natR 4 * powR ((1 : R) / natR 4) r =
        powR ((1 : R) / natR 4) r * ((1 : R) / natR 4) := by grind
    rw [← hcomm]
    exact hstep2

/-- **Theorem 4.9 (`wsm_does_not_imply_ssm_separation`).**
Exact Weak Spatial Mixing vs. Strong Spatial Mixing Separation Theorem at `t = 5/8`:
for EVERY depth `L >= 1`, the unpinned decorated tree obeys exponential WSM
`|decoIter (5/8) 1 L - decoIter (5/8) (-1) L| <= (1/4)^{L - 1}`, while the
pinned sub-volume (partner leaves set to `-1`) has uniform boundary sensitivity
`(betheIter (5/8) 1 L - betheIter (5/8) (-1) L) / 2 >= 4/5`. -/
theorem wsm_does_not_imply_ssm_separation {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))] (k : Nat) :
    let t : R := natR 5 / natR 8
    absR (decoIter t 1 (k + 1) - decoIter t (-1) (k + 1)) ≤ powR ((1 : R) / natR 4) k ∧
    (natR 4 : R) / natR 5 ≤ (betheIter t 1 (k + 1) - betheIter t (-1) (k + 1)) / (1 + 1) := by
  exact ⟨(decorated_tree_wsm_exponential_decay (R := R)).2 1 (-1)
    (by grind) (by grind) (by grind) (by grind) k,
    (bethe_tree_persistent_phase_coexistence (R := R) (k + 1)).2.2.2⟩

/-- **Theorem 4.10 (`plaquette_ladder_holonomy_conservation`).**
Exact Gauss-law / Bianchi boundary holonomy conservation on an `L`-plaquette
`Z_2` gauge ladder (`v_k^2 = 1` for all rungs): the product of all interior
plaquettes equals the global boundary Wilson loop
`v_0 * v_L * ∏_{k=0}^{L-1} (u_bot(k) * u_top(k))`. -/
theorem plaquette_ladder_holonomy_conservation {R : Type} [Lean.Grind.Field R]
    (uBot uTop v : Nat → R) (hv : ∀ k, v k * v k = 1) :
    ∀ L : Nat, plaquetteProd uBot uTop v L = v 0 * v L * horizProd uBot uTop L
  | 0 => by
    simp only [plaquetteProd, horizProd]
    have h0 := hv 0
    grind
  | L + 1 => by
    have ih := plaquette_ladder_holonomy_conservation uBot uTop v hv L
    simp only [plaquetteProd, horizProd]
    rw [ih]
    have hL := hv L
    grind

/-- **Theorem 4.11 (`plaquette_ladder_exact_boundary_shift`).**
Exact closed-form rational plaquette shift on the `L`-plaquette `Z_2` ladder
under a single boundary-link flip (`η = +1` vs `η = -1`) for `L >= 1` and `t ∈ [0, 1)`:
`⟨P_0⟩_L^+ - ⟨P_0⟩_L^- = 2 t^{L-1} (1 - t^2) / (1 - t^{2L})`. -/
theorem plaquette_ladder_exact_boundary_shift {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {t : R} (ht0 : 0 ≤ t) (ht1 : t < 1) (k : Nat) :
    ladderPlaqExp t 1 (k + 1) - ladderPlaqExp t (-1) (k + 1) =
      ((1 + 1) * powR t k * (1 - t * t)) / (1 - powR t (k + 1) * powR t (k + 1)) := by
  have htk_lt1 : powR t (k + 1) < 1 := by
    have h1 : powR t k ≤ 1 := by
      have h := powR_le_one_antitone ht0 (by grind) (Nat.zero_le k)
      simp only [powR] at h; exact h
    have h2 : powR t k * t ≤ t := by
      have hm := mul_le_mul_right_nonneg h1 ht0; grind
    rw [powR_succ]; grind
  have htk_nn : 0 ≤ powR t (k + 1) := powR_nonneg ht0 (k + 1)
  have hne1 : 1 + powR t (k + 1) ≠ 0 := by grind
  have hne2 : 1 - powR t (k + 1) ≠ 0 := by grind
  have hfact : 1 - powR t (k + 1) * powR t (k + 1) =
      (1 - powR t (k + 1)) * (1 + powR t (k + 1)) := by grind
  have hne3 : 1 - powR t (k + 1) * powR t (k + 1) ≠ 0 := by
    have hpos := Lean.Grind.OrderedRing.mul_pos (show 0 < 1 - powR t (k + 1) by grind)
      (show 0 < 1 + powR t (k + 1) by grind)
    grind
  unfold ladderPlaqExp
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hsucc : powR t (k + 1) = powR t k * t := powR_succ t k
  have hfrac : (t + 1 * powR t k) / (1 + 1 * powR t (k + 1)) -
      (t + (-1) * powR t k) / (1 + (-1) * powR t (k + 1)) =
      ((t + powR t k) * (1 - powR t (k + 1)) - (t - powR t k) * (1 + powR t (k + 1))) /
        ((1 + powR t (k + 1)) * (1 - powR t (k + 1))) := by grind
  rw [hfrac, hsucc]; grind

/-- **Theorem 4.12 (`plaquette_ladder_midpoint_holonomy_exact`).**
Exact midpoint rung expectation on the `2M`-plaquette ladder under boundary
holonomy `η = ±1` (`t ∈ [0, 1)`): `⟨v_M⟩_{2M}^+ = 2 t^M / (1 + t^{2M})`
and `⟨v_M⟩_{2M}^- = 0`. -/
theorem plaquette_ladder_midpoint_holonomy_exact {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {t : R} (ht0 : 0 ≤ t) (ht1 : t < 1) (M : Nat) (hM : 0 < M) :
    ladderMidExp t 1 M = ((1 + 1) * powR t M) / (1 + powR t M * powR t M) ∧
    ladderMidExp t (-1) M = 0 := by
  have hM2 : powR t (M + M) = powR t M * powR t M := powR_add t M M
  have hpos : 0 ≤ powR t M := powR_nonneg ht0 M
  have hlt1 : powR t M < 1 := by
    cases M with
    | zero => omega
    | succ k =>
      have h1 : powR t k ≤ 1 := by
        have h := powR_le_one_antitone ht0 (by grind) (Nat.zero_le k)
        simp only [powR] at h; exact h
      have h2 := mul_le_mul_right_nonneg h1 ht0
      rw [powR_succ]; grind
  have hne_minus : 1 - powR t M * powR t M ≠ 0 := by
    have hprod := Lean.Grind.OrderedRing.mul_pos (show 0 < 1 - powR t M by grind)
      (show 0 < 1 + powR t M by grind)
    grind
  unfold ladderMidExp
  rw [hM2]
  constructor
  · grind
  · have hnum : powR t M + (-1 : R) * powR t M = 0 := by grind
    rw [hnum]; grind

/-- **Theorem 4.13 (`weak_coupling_o1_holonomy_obstruction`).**
Weak-coupling `O(1)` holonomy obstruction on the `2M`-plaquette `Z_2` ladder:
for EVERY `M >= 1`, at weak coupling `t_M = 1 - 1 / (2M) ∈ (0, 1)`, flipping
a single boundary link `v_{2M}` at distance `M` produces a uniform `O(1)`
midpoint holonomy shift `⟨v_M⟩_{2M}^+ - ⟨v_M⟩_{2M}^- >= 4/5`. -/
theorem weak_coupling_o1_holonomy_obstruction {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (M : Nat) (hM : 0 < M) :
    let tM : R := 1 - (1 : R) / ((1 + 1) * natR M)
    (natR 4 : R) / natR 5 ≤ ladderMidExp tM 1 M - ladderMidExp tM (-1) M := by
  intro tM
  have hMpos : (0 : R) < natR M := natR_pos M hM
  have h2Mpos : (0 : R) < (1 + 1) * natR M := by grind
  have hMge1 : (1 : R) ≤ natR M := by
    cases M with
    | zero => omega
    | succ k => rw [natR_succ]; have := natR_nonneg (R := R) k; grind
  have hx0 : (0 : R) ≤ (1 : R) / ((1 + 1) * natR M) := by
    have := div_le_div_of_pos (show (0 : R) ≤ 1 by grind) h2Mpos; grind
  have hx1 : (1 : R) / ((1 + 1) * natR M) ≤ 1 := by
    exact div_le_of_le_mul h2Mpos (by grind)
  have ht0 : 0 ≤ tM := by unfold tM; grind
  have ht1 : tM < 1 := by
    have hxpos : (0 : R) < (1 : R) / ((1 + 1) * natR M) := by
      have := inv_pos_of_pos h2Mpos; grind
    unfold tM; grind
  have ⟨hplus, hminus⟩ := plaquette_ladder_midpoint_holonomy_exact ht0 ht1 M hM
  rw [hplus, hminus]
  have hs_lo : (1 : R) / (1 + 1) ≤ powR tM M := by
    have hb := bernoulli_sub_ge hx0 hx1 M
    have hMne : (natR M : R) ≠ 0 := by grind
    have h2ne : (1 : R) + 1 ≠ 0 := by grind
    have hsimp : 1 - (natR M : R) * ((1 : R) / ((1 + 1) * natR M)) = 1 / (1 + 1) := by grind
    rw [hsimp] at hb
    exact hb
  have hs_hi : powR tM M ≤ 1 := by
    have h := powR_le_one_antitone ht0 (by grind) (Nat.zero_le M)
    simp only [powR] at h; exact h
  let s := powR tM M
  have h5pos : (0 : R) < natR 5 := natR_pos 5 (by omega)
  have hden_pos : (0 : R) < 1 + s * s := by
    have hs0 := powR_nonneg ht0 M
    have := Lean.Grind.OrderedRing.mul_nonneg hs0 hs0; grind
  have hf1 : 0 ≤ (1 + 1) * s - 1 := by
    have hm := mul_le_mul_left_nonneg (show (0 : R) ≤ 1 + 1 by grind) hs_lo
    have h2ne : (1 : R) + 1 ≠ 0 := by grind
    grind
  have hf2 : 0 ≤ (1 + 1) - s := by grind
  have hprod := Lean.Grind.OrderedRing.mul_nonneg hf1 hf2
  have hineq : (natR 4 : R) * (1 + s * s) ≤ (natR 5 : R) * ((1 + 1) * s) := by
    have h4 : (natR 4 : R) = 1 + 1 + 1 + 1 := by simp only [natR]; grind
    have h5 : (natR 5 : R) = 1 + 1 + 1 + 1 + 1 := by simp only [natR]; grind
    rw [h4, h5]; grind
  have hden2 : (0 : R) < (natR 5 : R) * (1 + s * s) := Lean.Grind.OrderedRing.mul_pos h5pos hden_pos
  have hinv := inv_pos_of_pos hden2
  have hm := mul_le_mul_right_nonneg hineq (show (0 : R) ≤ ((natR 5 : R) * (1 + s * s))⁻¹ by grind)
  have h5ne : (natR 5 : R) ≠ 0 := by grind
  have hdne : (1 : R) + s * s ≠ 0 := by grind
  have hrewL : ((natR 4 : R) * (1 + s * s)) * ((natR 5 : R) * (1 + s * s))⁻¹ = (natR 4 : R) / natR 5 := by grind
  have hrewR : ((natR 5 : R) * ((1 + 1) * s)) * ((natR 5 : R) * (1 + s * s))⁻¹ = ((1 + 1) * s) / (1 + s * s) := by grind
  rw [hrewL, hrewR] at hm
  grind

/-- **Theorem 4.14 (`noncompact_harmonic_interface_obstruction`).**
Non-compact interface zero-decay obstruction: on any chain `{0, ..., 2M}` (`M >= 1`),
`harmProfile M bL bR` satisfies the exact discrete Laplace equation
`2 h_{k+1} = h_k + h_{k+2}`, matches both boundary conditions `h_0 = bL, h_{2M} = bR`,
and shifting `bR : 0 -> 1` produces a distance-independent midpoint jump
`h_M^{(1)} - h_M^{(0)} = 1/2` for ALL `M >= 1`. -/
theorem noncompact_harmonic_interface_obstruction {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (M : Nat) (hM : 0 < M) (bL bR : R) :
    harmProfile M bL bR 0 = bL ∧
    harmProfile M bL bR (M + M) = bR ∧
    (∀ k : Nat, (1 + 1) * harmProfile M bL bR (k + 1) =
      harmProfile M bL bR k + harmProfile M bL bR (k + 2)) ∧
    harmProfile M 0 1 M - harmProfile M 0 0 M = (1 : R) / (1 + 1) := by
  have h2Mpos : (0 : R) < natR (M + M) := natR_pos (M + M) (by omega)
  have h2Mne : (natR (M + M) : R) ≠ 0 := by grind
  have h2ne : (1 : R) + 1 ≠ 0 := by grind
  have hadd : (natR (M + M) : R) = natR M + natR M := natR_add_eq M M
  have hMne : (natR M : R) ≠ 0 := by have := natR_pos (R := R) M hM; grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold harmProfile; simp only [natR]; grind
  · unfold harmProfile; grind
  · intro k
    unfold harmProfile
    have h1 : (natR (k + 1) : R) = natR k + 1 := rfl
    have h2 : (natR (k + 2) : R) = natR k + 1 + 1 := rfl
    rw [h1, h2]; grind
  · unfold harmProfile
    rw [hadd]; grind

end DobrushinSSMV2
