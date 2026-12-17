/-!
# DobrushinCore

Standalone zero-Mathlib Lean 4.36.0 formalization of finite-volume Gibbs
specifications, Dobrushin interdependence matrices `C_{ij} >= 0`, exact
`l_infty` / `l_1` contraction, Neumann-series Green's matrix `(I - C)^{-1}`,
Dobrushin uniqueness, total-variation / oscillation coupling inequalities, and
site-by-site telescoping path interpolation over arbitrary ordered fields.
-/

namespace DobrushinSSMV2

/-- Canonical embedding of `Nat` into any `Lean.Grind.Field R`. -/
def natR {R : Type} [Lean.Grind.Field R] : Nat → R
  | 0 => 0
  | n + 1 => natR n + 1

theorem natR_zero {R : Type} [Lean.Grind.Field R] : (natR 0 : R) = 0 := rfl
theorem natR_succ {R : Type} [Lean.Grind.Field R] (n : Nat) :
    (natR (n + 1) : R) = natR n + 1 := rfl

theorem natR_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (n : Nat) : (0 : R) ≤ natR n := by
  induction n with
  | zero => simp only [natR]; grind
  | succ k ih => rw [natR_succ]; grind

theorem natR_pos {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (n : Nat) (hn : 0 < n) : (0 : R) < natR n := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => simp only [natR]; grind
    | succ m ih => rw [natR_succ]; grind

/-- Ordered-field monotonicity of left multiplication by a nonnegative scalar. -/
theorem mul_le_mul_left_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {a b c : R} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  have h := Lean.Grind.OrderedRing.mul_nonneg ha (show 0 ≤ c - b by grind)
  grind

/-- Ordered-field monotonicity of right multiplication by a nonnegative scalar. -/
theorem mul_le_mul_right_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ b - a by grind) hc
  grind

/-- Reciprocal of a strictly positive element in an ordered field is strictly positive. -/
theorem inv_pos_of_pos {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {x : R} (hx : 0 < x) : (0 : R) < x⁻¹ := by
  rcases Std.IsLinearOrder.le_total (0 : R) x⁻¹ with hge | hle
  · have hne : x ≠ 0 := by grind
    have hmul : x * x⁻¹ = 1 := by grind
    have hinv_ne : x⁻¹ ≠ 0 := by
      intro hz; rw [hz] at hmul; grind
    grind
  · have hm := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ -x⁻¹ by grind)
    have hne : x ≠ 0 := by grind
    grind

/-- From `a * b ≤ c` with `0 < a`, deduce `b ≤ c / a`. -/
theorem le_div_of_mul_le {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {a b c : R} (ha : 0 < a) (h : a * b ≤ c) : b ≤ c / a := by
  have hinv := inv_pos_of_pos ha
  have hm := mul_le_mul_right_nonneg h (show (0 : R) ≤ a⁻¹ by grind)
  have hne : a ≠ 0 := by grind
  grind

/-- From `a ≤ b * c` with `0 < c`, deduce `a / c ≤ b`. -/
theorem div_le_of_le_mul {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {a b c : R} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have hinv := inv_pos_of_pos hc
  have hm := mul_le_mul_right_nonneg h (show (0 : R) ≤ c⁻¹ by grind)
  have hne : c ≠ 0 := by grind
  grind

/-- Division preserves `≤` when dividing by a strictly positive element. -/
theorem div_le_div_of_pos {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {a b c : R} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  have hinv := inv_pos_of_pos hc
  have hm := mul_le_mul_right_nonneg hab (show (0 : R) ≤ c⁻¹ by grind)
  grind

/-- Natural-number power in any `Lean.Grind.Field R`. -/
def powR {R : Type} [Lean.Grind.Field R] (x : R) : Nat → R
  | 0 => 1
  | k + 1 => powR x k * x

theorem powR_zero {R : Type} [Lean.Grind.Field R] (x : R) : powR x 0 = 1 := rfl
theorem powR_succ {R : Type} [Lean.Grind.Field R] (x : R) (k : Nat) :
    powR x (k + 1) = powR x k * x := rfl

theorem powR_one {R : Type} [Lean.Grind.Field R] (k : Nat) : powR (1 : R) k = 1 := by
  induction k with
  | zero => rfl
  | succ m ih => rw [powR_succ, ih]; grind

theorem powR_add {R : Type} [Lean.Grind.Field R] (x : R) (m n : Nat) :
    powR x (m + n) = powR x m * powR x n := by
  induction n with
  | zero => simp only [Nat.add_zero, powR]; grind
  | succ k ih => rw [Nat.add_succ, powR_succ, ih, powR_succ]; grind

theorem powR_mul_base {R : Type} [Lean.Grind.Field R] (x y : R) (k : Nat) :
    powR (x * y) k = powR x k * powR y k := by
  induction k with
  | zero => simp only [powR]; grind
  | succ m ih => rw [powR_succ, ih, powR_succ, powR_succ]; grind

theorem powR_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {x : R} (hx : 0 ≤ x) (k : Nat) : (0 : R) ≤ powR x k := by
  induction k with
  | zero => simp only [powR]; grind
  | succ m ih =>
    rw [powR_succ]
    exact Lean.Grind.OrderedRing.mul_nonneg ih hx

theorem powR_pos {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {x : R} (hx : 0 < x) (k : Nat) : (0 : R) < powR x k := by
  induction k with
  | zero => simp only [powR]; grind
  | succ m ih =>
    rw [powR_succ]
    exact Lean.Grind.OrderedRing.mul_pos ih hx

theorem powR_mono {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) (k : Nat) :
    powR x k ≤ powR y k := by
  induction k with
  | zero => simp only [powR]; grind
  | succ m ih =>
    rw [powR_succ, powR_succ]
    have hy : 0 ≤ y := Std.IsPreorder.le_trans _ _ _ hx hxy
    have h1 := mul_le_mul_right_nonneg ih hx
    have h2 := mul_le_mul_left_nonneg (powR_nonneg hy m) hxy
    grind

theorem powR_ge_one_mono {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {r : R} (hr : 1 ≤ r) {m n : Nat} (hmn : m ≤ n) :
    powR r m ≤ powR r n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [powR_add]
  have h1 : (1 : R) ≤ powR r k := by
    have h := powR_mono (show (0 : R) ≤ 1 by grind) hr k
    rw [powR_one] at h
    exact h
  have hpm : 0 ≤ powR r m := powR_nonneg (by grind) m
  have hmul := mul_le_mul_left_nonneg hpm h1
  grind

theorem powR_le_one_antitone {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {q : R} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    powR q n ≤ powR q m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [powR_add]
  have h1 : powR q k ≤ 1 := by
    have h := powR_mono hq0 hq1 k
    rw [powR_one] at h
    exact h
  have hpm : 0 ≤ powR q m := powR_nonneg hq0 m
  have hmul := mul_le_mul_left_nonneg hpm h1
  grind

/-- Exact finite sum over `Fin n`. -/
def sumFin {R : Type} [Lean.Grind.Field R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero {R : Type} [Lean.Grind.Field R] (n : Nat) :
    sumFin n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; grind

theorem sumFin_congr {R : Type} [Lean.Grind.Field R] {n : Nat}
    {f g : Fin n → R} (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_add {R : Type} [Lean.Grind.Field R] {n : Nat}
    (f g : Fin n → R) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumFin_sub {R : Type} [Lean.Grind.Field R] {n : Nat}
    (f g : Fin n → R) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumFin_smul_left {R : Type} [Lean.Grind.Field R] {n : Nat}
    (c : R) (f : Fin n → R) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumFin_smul_right {R : Type} [Lean.Grind.Field R] {n : Nat}
    (f : Fin n → R) (c : R) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumFin_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {f : Fin n → R} (hf : ∀ i, 0 ≤ f i) :
    (0 : R) ≤ sumFin n f := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => hf i.castSucc)
    have h2 := hf ⟨k, Nat.lt_succ_self k⟩
    grind

theorem sumFin_mono {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    grind

theorem sumFin_swap {R : Type} [Lean.Grind.Field R] {m n : Nat}
    (f : Fin m → Fin n → R) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_const {R : Type} [Lean.Grind.Field R] (n : Nat) (c : R) :
    sumFin n (fun _ => c) = natR n * c := by
  induction n with
  | zero => simp only [sumFin, natR]; grind
  | succ k ih => simp only [sumFin, natR, ih]; grind

theorem sumFin_single {R : Type} [Lean.Grind.Field R] {n : Nat}
    (i0 : Fin n) (x : R) :
    sumFin n (fun i => if i = i0 then x else 0) = x := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [sumFin]
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi0
      have h0 : sumFin k (fun i : Fin k =>
          if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then x else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero k
        · intro i
          have hne : i.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro heq
            have : i.val = k := congrArg Fin.val heq
            omega
          simp only [hne, ↓reduceIte]
      rw [h0]
      simp only [↓reduceIte]
      grind
    · have hlt : i0.val < k := by omega
      let j0 : Fin k := ⟨i0.val, hlt⟩
      have hi0 : i0 = j0.castSucc := Fin.ext rfl
      have hneLast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i0 := by
        intro heq
        have : k = i0.val := congrArg Fin.val heq
        omega
      simp only [hneLast, ↓reduceIte]
      have hcast : sumFin k (fun i : Fin k => if i.castSucc = i0 then x else 0) =
          sumFin k (fun i : Fin k => if i = j0 then x else 0) := by
        apply sumFin_congr
        intro i
        by_cases hc : i = j0
        · subst hc
          simp only [hi0, ↓reduceIte]
        · have hc' : i.castSucc ≠ i0 := by
            intro heq
            apply hc
            apply Fin.ext
            have hval : i.castSucc.val = i0.val := congrArg Fin.val heq
            exact hval
          simp only [hc, hc', ↓reduceIte]
      rw [hcast, ih j0]
      grind

theorem sumFin_le_of_nonneg_term {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {f : Fin n → R} (hf : ∀ i, 0 ≤ f i) (i0 : Fin n) :
    f i0 ≤ sumFin n f := by
  have h1 : f i0 = sumFin n (fun i => if i = i0 then f i0 else 0) :=
    (sumFin_single i0 (f i0)).symm
  rw [h1]
  apply sumFin_mono
  intro i
  by_cases h : i = i0
  · subst h; simp only [↓reduceIte]; grind
  · simp only [h, ↓reduceIte]; exact hf i

/-- Absolute value in an ordered field with decidable `≤`. -/
def absR {R : Type} [Neg R] [Zero R] [LE R] [DecidableRel (LE.le (α := R))] (x : R) : R :=
  if 0 ≤ x then x else -x

theorem absR_zero {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))] : absR (0 : R) = 0 := by
  unfold absR
  have h : (0 : R) ≤ 0 := by grind
  simp only [h, ↓reduceIte]

theorem absR_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))] (x : R) : (0 : R) ≤ absR x := by
  unfold absR
  split <;> grind

theorem le_absR {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))] (x : R) : x ≤ absR x := by
  unfold absR
  split <;> grind

theorem neg_le_absR {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))] (x : R) : -x ≤ absR x := by
  unfold absR
  split <;> grind

theorem absR_le_iff {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))] (x b : R) :
    absR x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  unfold absR
  split <;> grind

theorem absR_add_le {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))] (x y : R) :
    absR (x + y) ≤ absR x + absR y := by
  rw [absR_le_iff]
  have hx1 := le_absR x; have hx2 := neg_le_absR x
  have hy1 := le_absR y; have hy2 := neg_le_absR y
  grind

theorem absR_sumFin_le {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))] {n : Nat} (f : Fin n → R) :
    absR (sumFin n f) ≤ sumFin n (fun i => absR (f i)) := by
  induction n with
  | zero =>
    simp only [sumFin, absR_zero]
    grind
  | succ k ih =>
    simp only [sumFin]
    have h1 := absR_add_le (sumFin k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)
    have h2 := ih (fun i => f i.castSucc)
    grind

/-- Finite maximum of a nonempty vector `Fin (n + 1) → R`. -/
def maxFin {R : Type} [LE R] [DecidableRel (LE.le (α := R))] :
    (n : Nat) → (Fin (n + 1) → R) → R
  | 0, f => f ⟨0, Nat.zero_lt_one⟩
  | n + 1, f =>
    let m := maxFin n (fun i => f i.castSucc)
    let last := f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    if m ≤ last then last else m

theorem le_maxFin {R : Type} [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R]
    [DecidableRel (LE.le (α := R))] :
    ∀ (n : Nat) (f : Fin (n + 1) → R) (i : Fin (n + 1)), f i ≤ maxFin n f
  | 0, f, i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi; simp only [maxFin]; exact Std.IsPreorder.le_refl _
  | n + 1, f, i => by
    simp only [maxFin]
    by_cases hlast : i.val = n + 1
    · have hi : i = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hlast
      subst hi
      split
      · exact Std.IsPreorder.le_refl _
      · rename_i hnot
        have := Std.IsLinearOrder.le_total (maxFin n (fun i => f i.castSucc)) (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
        rcases this with h | h
        · exact absurd h hnot
        · exact h
    · have hlt : i.val < n + 1 := by omega
      let j : Fin (n + 1) := ⟨i.val, hlt⟩
      have hi : f i = f j.castSucc := by
        congr 1
      rw [hi]
      have hih := le_maxFin n (fun k => f k.castSucc) j
      split
      · rename_i hle
        exact Std.IsPreorder.le_trans _ _ _ hih hle
      · exact hih

theorem maxFin_attained {R : Type} [LE R] [DecidableRel (LE.le (α := R))] :
    ∀ (n : Nat) (f : Fin (n + 1) → R), ∃ i : Fin (n + 1), maxFin n f = f i
  | 0, _ => ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  | n + 1, f => by
    simp only [maxFin]
    split
    · exact ⟨⟨n + 1, Nat.lt_succ_self (n + 1)⟩, rfl⟩
    · obtain ⟨j, hj⟩ := maxFin_attained n (fun k => f k.castSucc)
      exact ⟨j.castSucc, hj⟩

/-- Finite geometric sum `∑_{k=0}^{K-1} q^k`. -/
def geomSum {R : Type} [Lean.Grind.Field R] (q : R) : Nat → R
  | 0 => 0
  | k + 1 => geomSum q k + powR q k

theorem geomSum_identity {R : Type} [Lean.Grind.Field R] (q : R) (K : Nat) :
    (1 - q) * geomSum q K = 1 - powR q K := by
  induction K with
  | zero => simp only [geomSum, powR]; grind
  | succ k ih =>
    simp only [geomSum, powR]
    grind

-- =========================================================================
-- Matrix Algebra for Dobrushin Interdependence Matrices C : Fin n → Fin n → R
-- =========================================================================

/-- Identity matrix on `Fin n`. -/
def matId {R : Type} [Lean.Grind.Field R] (n : Nat) (i j : Fin n) : R :=
  if i = j then 1 else 0

/-- Matrix-vector product `(A v)_i = ∑_j A_{ij} v_j`. -/
def matVec {R : Type} [Lean.Grind.Field R] {n : Nat}
    (A : Fin n → Fin n → R) (v : Fin n → R) (i : Fin n) : R :=
  sumFin n (fun j => A i j * v j)

/-- Row-vector-matrix product `(v^T A)_j = ∑_i v_i A_{ij}`. -/
def vecMat {R : Type} [Lean.Grind.Field R] {n : Nat}
    (v : Fin n → R) (A : Fin n → Fin n → R) (j : Fin n) : R :=
  sumFin n (fun i => v i * A i j)

/-- Matrix multiplication `(A B)_{ij} = ∑_k A_{ik} B_{kj}`. -/
def matMul {R : Type} [Lean.Grind.Field R] {n : Nat}
    (A B : Fin n → Fin n → R) (i j : Fin n) : R :=
  sumFin n (fun k => A i k * B k j)

/-- Matrix power `A^k`. -/
def matPow {R : Type} [Lean.Grind.Field R] {n : Nat}
    (A : Fin n → Fin n → R) : Nat → (Fin n → Fin n → R)
  | 0 => matId n
  | k + 1 => matMul A (matPow A k)

/-- Row sum `∑_j A_{ij}`. -/
def rowSum {R : Type} [Lean.Grind.Field R] {n : Nat}
    (A : Fin n → Fin n → R) (i : Fin n) : R :=
  sumFin n (fun j => A i j)

/-- Finite Neumann partial sum `∑_{k=0}^{K-1} (C^k b)_i`. -/
def neumannVec {R : Type} [Lean.Grind.Field R] {n : Nat}
    (C : Fin n → Fin n → R) (b : Fin n → R) : Nat → (Fin n → R)
  | 0 => fun _ => 0
  | k + 1 => fun i => neumannVec C b k i + matVec (matPow C k) b i

theorem matId_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (n : Nat) (i j : Fin n) : (0 : R) ≤ matId n i j := by
  unfold matId
  split <;> grind

theorem matVec_id {R : Type} [Lean.Grind.Field R] {n : Nat} (v : Fin n → R) (i : Fin n) :
    matVec (matId n) v i = v i := by
  unfold matVec matId
  have h : (fun j => (if i = j then (1 : R) else 0) * v j) =
      (fun j => if j = i then v i else 0) := by
    funext j
    by_cases hij : j = i
    · subst hij; simp only [↓reduceIte]; grind
    · have hij' : i ≠ j := fun h => hij h.symm
      simp only [hij, hij', ↓reduceIte]; grind
  rw [h]
  exact sumFin_single i (v i)

theorem matVec_add {R : Type} [Lean.Grind.Field R] {n : Nat}
    (A : Fin n → Fin n → R) (u v : Fin n → R) (i : Fin n) :
    matVec A (fun j => u j + v j) i = matVec A u i + matVec A v i := by
  unfold matVec
  have h : (fun j => A i j * (u j + v j)) = (fun j => A i j * u j + A i j * v j) := by
    funext j; grind
  rw [h, sumFin_add]

theorem matVec_mul {R : Type} [Lean.Grind.Field R] {n : Nat}
    (A B : Fin n → Fin n → R) (v : Fin n → R) (i : Fin n) :
    matVec (matMul A B) v i = matVec A (matVec B v) i := by
  unfold matVec matMul
  have h1 : sumFin n (fun j => sumFin n (fun k => A i k * B k j) * v j) =
      sumFin n (fun j => sumFin n (fun k => A i k * (B k j * v j))) := by
    apply sumFin_congr
    intro j
    rw [← sumFin_smul_right]
    apply sumFin_congr; intro k; grind
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro k
  rw [sumFin_smul_left]

theorem matVec_mono {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {A : Fin n → Fin n → R} (hA : ∀ i j, 0 ≤ A i j)
    {u v : Fin n → R} (huv : ∀ j, u j ≤ v j) (i : Fin n) :
    matVec A u i ≤ matVec A v i := by
  unfold matVec
  apply sumFin_mono
  intro j
  exact mul_le_mul_left_nonneg (hA i j) (huv j)

theorem matMul_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {A B : Fin n → Fin n → R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : Fin n) :
    (0 : R) ≤ matMul A B i j := by
  unfold matMul
  apply sumFin_nonneg
  intro k
  exact Lean.Grind.OrderedRing.mul_nonneg (hA i k) (hB k j)

-- =========================================================================
-- HEADLINE THEOREMS (14 in DobrushinCore)
-- =========================================================================

/-- **Theorem 1.1 (`matPow_nonneg`).**
All powers `C^k` of a nonnegative Dobrushin interdependence matrix `C >= 0`
are entrywise nonnegative. -/
theorem matPow_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {C : Fin n → Fin n → R} (hC : ∀ i j, 0 ≤ C i j) :
    ∀ k i j, (0 : R) ≤ matPow C k i j
  | 0, i, j => matId_nonneg n i j
  | k + 1, i, j => matMul_nonneg hC (matPow_nonneg hC k) i j

/-- **Theorem 1.2 (`rowSum_matMul_le`).**
Sub-multiplicativity of the Dobrushin `l_infty` operator norm on nonnegative matrices. -/
theorem rowSum_matMul_le {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {A B : Fin n → Fin n → R} {α β : R}
    (hA : ∀ i j, 0 ≤ A i j) (hβ : 0 ≤ β)
    (hrowA : ∀ i, rowSum A i ≤ α) (hrowB : ∀ i, rowSum B i ≤ β) (i : Fin n) :
    rowSum (matMul A B) i ≤ α * β := by
  unfold rowSum matMul
  rw [sumFin_swap]
  have hstep : sumFin n (fun k => sumFin n (fun j => A i k * B k j)) ≤
      sumFin n (fun k => A i k * β) := by
    apply sumFin_mono
    intro k
    rw [sumFin_smul_left]
    exact mul_le_mul_left_nonneg (hA i k) (hrowB k)
  rw [sumFin_smul_right] at hstep
  have hstep2 : sumFin n (fun k => A i k) * β ≤ α * β :=
    mul_le_mul_right_nonneg (hrowA i) hβ
  exact Std.IsPreorder.le_trans _ _ _ hstep hstep2

/-- **Theorem 1.3 (`rowSum_matPow_le`).**
If `C >= 0` has row sums bounded by `α >= 0`, then every row sum of `C^k`
is bounded by `α^k`. -/
theorem rowSum_matPow_le {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {C : Fin n → Fin n → R} {α : R}
    (hC : ∀ i j, 0 ≤ C i j) (hα : 0 ≤ α)
    (hrow : ∀ i, rowSum C i ≤ α) :
    ∀ k i, rowSum (matPow C k) i ≤ powR α k
  | 0, i => by
    unfold matPow rowSum matId powR
    have h : (fun j : Fin n => if i = j then (1 : R) else 0) =
        (fun j : Fin n => if j = i then (1 : R) else 0) := by
      funext j
      by_cases hij : j = i
      · subst hij; simp only [↓reduceIte]
      · have hij' : i ≠ j := fun h => hij h.symm
        simp only [hij, hij', ↓reduceIte]
    rw [h, sumFin_single]
    grind
  | k + 1, i => by
    unfold matPow
    have ih := rowSum_matPow_le hC hα hrow k
    have h := rowSum_matMul_le hC (powR_nonneg hα k) hrow ih i
    rw [powR_succ]
    grind

/-- **Theorem 1.4 (`dobrushin_l1_left_contraction`).**
Dual `l_1` contraction on oscillation vectors `δ >= 0`: under the row-sum
Dobrushin bound `max_i ∑_j C_{ij} <= α`, `∑_j (δ^T C^k)_j <= α^k ∑_i δ_i`. -/
theorem dobrushin_l1_left_contraction {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {C : Fin n → Fin n → R} {α : R}
    (hC : ∀ i j, 0 ≤ C i j) (hα : 0 ≤ α)
    (hrow : ∀ i, rowSum C i ≤ α)
    {δ : Fin n → R} (hδ : ∀ i, 0 ≤ δ i) (k : Nat) :
    sumFin n (vecMat δ (matPow C k)) ≤ powR α k * sumFin n δ := by
  unfold vecMat
  rw [sumFin_swap]
  have h1 : sumFin n (fun i => sumFin n (fun j => δ i * matPow C k i j)) ≤
      sumFin n (fun i => δ i * powR α k) := by
    apply sumFin_mono
    intro i
    rw [sumFin_smul_left]
    exact mul_le_mul_left_nonneg (hδ i) (rowSum_matPow_le hC hα hrow k i)
  rw [sumFin_smul_right] at h1
  grind

/-- **Theorem 1.5 (`dobrushin_iterate_ineq`).**
Exact `K`-step Dobrushin iteration: any discrepancy vector satisfying
`d_i <= (C d)_i + b_i` obeys `d_i <= ∑_{k=0}^{K-1} (C^k b)_i + (C^K d)_i`. -/
theorem dobrushin_iterate_ineq {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {C : Fin n → Fin n → R} (hC : ∀ i j, 0 ≤ C i j)
    {d b : Fin n → R} (hstep : ∀ i, d i ≤ matVec C d i + b i) :
    ∀ K i, d i ≤ neumannVec C b K i + matVec (matPow C K) d i
  | 0, i => by
    simp only [neumannVec, matPow, matVec_id]
    grind
  | K + 1, i => by
    have ih := dobrushin_iterate_ineq hC hstep K
    have hCk : ∀ r s, 0 ≤ matPow C K r s := matPow_nonneg hC K
    have h1 := matVec_mono hCk hstep i
    rw [matVec_add] at h1
    have hmul : matVec (matPow C K) (matVec C d) i = matVec (matPow C (K + 1)) d i := by
      have hcomm : ∀ m, matMul (matPow C m) C = matPow C (m + 1) := by
        intro m
        induction m with
        | zero =>
          funext r s
          simp only [matPow, matMul, matId]
          have h : (fun k : Fin n => (if r = k then (1 : R) else 0) * C k s) =
              (fun k : Fin n => if k = r then C r s else 0) := by
            funext k
            by_cases hkr : k = r
            · subst hkr; simp only [↓reduceIte]; grind
            · have hkr' : r ≠ k := fun h => hkr h.symm
              simp only [hkr, hkr', ↓reduceIte]; grind
          rw [h, sumFin_single]
          have h2 : (fun k : Fin n => C r k * (if k = s then (1 : R) else 0)) =
              (fun k : Fin n => if k = s then C r s else 0) := by
            funext k
            by_cases hks : k = s
            · subst hks; simp only [↓reduceIte]; grind
            · simp only [hks, ↓reduceIte]; grind
          rw [h2, sumFin_single]
        | succ m ihm =>
          funext r s
          have hassoc : ∀ (X Y Z : Fin n → Fin n → R),
              matMul (matMul X Y) Z r s = matMul X (matMul Y Z) r s := by
            intro X Y Z
            unfold matMul
            have ha : sumFin n (fun k => sumFin n (fun l => X r l * Y l k) * Z k s) =
                sumFin n (fun k => sumFin n (fun l => X r l * (Y l k * Z k s))) := by
              apply sumFin_congr; intro k
              rw [← sumFin_smul_right]
              apply sumFin_congr; intro l; grind
            rw [ha, sumFin_swap]
            apply sumFin_congr; intro l
            rw [sumFin_smul_left]
          change matMul (matMul C (matPow C m)) C r s = matMul C (matPow C (m + 1)) r s
          rw [hassoc, ihm]
      rw [← matVec_mul, hcomm K]
    have hstep_i := ih i
    simp only [neumannVec]
    rw [hmul] at h1
    grind

/-- **Theorem 1.6 (`dobrushin_finite_horizon_bound`).**
Quantitative `K`-step uniform Dobrushin bound: under `rowSum C <= α < 1`,
`b <= M_b`, and `d <= M_d`, `d_i <= ((1 - α^K)/(1 - α)) M_b + α^K M_d`. -/
theorem dobrushin_finite_horizon_bound {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n : Nat} {C : Fin n → Fin n → R} {α M_b M_d : R}
    (hC : ∀ i j, 0 ≤ C i j) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrow : ∀ i, rowSum C i ≤ α)
    {d b : Fin n → R} (hMb : 0 ≤ M_b) (hMd : 0 ≤ M_d)
    (hb : ∀ i, b i ≤ M_b) (hd : ∀ i, d i ≤ M_d)
    (hstep : ∀ i, d i ≤ matVec C d i + b i) (K : Nat) (i : Fin n) :
    d i ≤ ((1 - powR α K) / (1 - α)) * M_b + powR α K * M_d := by
  have hit := dobrushin_iterate_ineq hC hstep K i
  have hvec_bound : ∀ k (v : Fin n → R) (M : R),
      0 ≤ M → (∀ j, v j ≤ M) → ∀ r, matVec (matPow C k) v r ≤ powR α k * M := by
    intro k v M hM hv r
    have hCk := matPow_nonneg hC k
    have h1 : matVec (matPow C k) v r ≤ matVec (matPow C k) (fun _ => M) r :=
      matVec_mono hCk hv r
    have h2 : matVec (matPow C k) (fun _ => M) r = rowSum (matPow C k) r * M := by
      unfold matVec rowSum
      exact sumFin_smul_right _ M
    have h3 := mul_le_mul_right_nonneg (rowSum_matPow_le hC hα0 hrow k r) hM
    grind
  have hneu : ∀ k r, neumannVec C b k r ≤ geomSum α k * M_b := by
    intro k
    induction k with
    | zero =>
      intro r; simp only [neumannVec, geomSum]; grind
    | succ m ih =>
      intro r
      simp only [neumannVec, geomSum]
      have h1 := ih r
      have h2 := hvec_bound m b M_b hMb hb r
      grind
  have hA := hneu K i
  have hB := hvec_bound K d M_d hMd hd i
  have hgeom : geomSum α K = (1 - powR α K) / (1 - α) := by
    have hne : (1 : R) - α ≠ 0 := by grind
    have hid := geomSum_identity α K
    grind
  rw [hgeom] at hA
  grind

/-- **Theorem 1.7 (`dobrushin_linf_contraction`).**
Exact Dobrushin `l_infty` contraction theorem over any ordered field (without
taking limits): if `d_i <= (C d)_i + b_i`, `d >= 0`, `b_i <= M_b`, and
`rowSum C <= α < 1`, then `d_i <= M_b / (1 - α)` for every site `i`. -/
theorem dobrushin_linf_contraction {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} {C : Fin n → Fin n → R} {α M_b : R}
    (hC : ∀ i j, 0 ≤ C i j) (hα1 : α < 1)
    (hrow : ∀ i, rowSum C i ≤ α)
    {d b : Fin n → R} (hd0 : ∀ i, 0 ≤ d i) (hb : ∀ i, b i ≤ M_b)
    (hstep : ∀ i, d i ≤ matVec C d i + b i) (i : Fin n) :
    d i ≤ M_b / (1 - α) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let M := maxFin m d
    have hM_ge : ∀ j, d j ≤ M := le_maxFin m d
    obtain ⟨i0, hi0⟩ := maxFin_attained m d
    have hM0 : 0 ≤ M := Std.IsPreorder.le_trans _ _ _ (hd0 i0) (hM_ge i0)
    have h1 : d i0 ≤ matVec C d i0 + b i0 := hstep i0
    have h2 : matVec C d i0 ≤ matVec C (fun _ => M) i0 := matVec_mono hC hM_ge i0
    have h3 : matVec C (fun _ => M) i0 = rowSum C i0 * M := by
      unfold matVec rowSum; exact sumFin_smul_right _ M
    have h4 := mul_le_mul_right_nonneg (hrow i0) hM0
    have hbi0 := hb i0
    have hM_ineq : (1 - α) * M ≤ M_b := by grind
    have hpos : (0 : R) < 1 - α := by grind
    have hdiv : M ≤ M_b / (1 - α) := le_div_of_mul_le hpos hM_ineq
    exact Std.IsPreorder.le_trans _ _ _ (hM_ge i) hdiv

/-- **Theorem 1.8 (`dobrushin_uniqueness_zero_mismatch`).**
Dobrushin uniqueness theorem: under `rowSum C <= α < 1`, if two Gibbs states
have zero exterior mismatch (`b_i = 0`) and nonnegative site discrepancy
`d_i <= (C d)_i`, then `d_i = 0` identically. -/
theorem dobrushin_uniqueness_zero_mismatch {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} {C : Fin n → Fin n → R} {α : R}
    (hC : ∀ i j, 0 ≤ C i j) (hα1 : α < 1)
    (hrow : ∀ i, rowSum C i ≤ α)
    {d : Fin n → R} (hd0 : ∀ i, 0 ≤ d i)
    (hstep : ∀ i, d i ≤ matVec C d i) (i : Fin n) :
    d i = 0 := by
  have hle := dobrushin_linf_contraction hC hα1 hrow hd0 (M_b := 0) (b := fun _ => 0)
    (fun _ => by grind) (fun j => by have := hstep j; grind) i
  have hne : (1 : R) - α ≠ 0 := by grind
  have h0 : (0 : R) / (1 - α) = 0 := by grind
  have hdi0 := hd0 i
  grind

/-- **Theorem 1.9 (`dobrushin_neumann_inverse_rowsum`).**
If `D >= 0` satisfies the resolvent identity `D = I + C D` and `rowSum C <= α < 1`,
then every row sum of `D` is bounded by `1 / (1 - α)`. -/
theorem dobrushin_neumann_inverse_rowsum {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} {C D : Fin n → Fin n → R} {α : R}
    (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ i j, 0 ≤ D i j)
    (hα1 : α < 1) (hrow : ∀ i, rowSum C i ≤ α)
    (hres : ∀ i j, D i j = matId n i j + matMul C D i j) (i : Fin n) :
    rowSum D i ≤ 1 / (1 - α) := by
  let r : Fin n → R := fun k => rowSum D k
  have hr0 : ∀ k, 0 ≤ r k := fun k => sumFin_nonneg (fun j => hD k j)
  have hstep : ∀ k, r k ≤ matVec C r k + (1 : R) := by
    intro k
    have heq : r k = rowSum (matId n) k + rowSum (matMul C D) k := by
      unfold r rowSum
      rw [← sumFin_add]
      apply sumFin_congr; intro j; exact hres k j
    have hid : rowSum (matId (R := R) n) k = (1 : R) := by
      unfold rowSum matId
      have h : (fun j : Fin n => if k = j then (1 : R) else 0) =
          (fun j : Fin n => if j = k then (1 : R) else 0) := by
        funext j
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]
        · have hjk' : k ≠ j := fun h => hjk h.symm
          simp only [hjk, hjk', ↓reduceIte]
      rw [h, sumFin_single]
    have hcd : rowSum (matMul C D) k = matVec C r k := by
      unfold rowSum matMul matVec r
      rw [sumFin_swap]
      apply sumFin_congr; intro l
      rw [sumFin_smul_left]; rfl
    rw [heq, hid, hcd]; grind
  exact dobrushin_linf_contraction hC hα1 hrow hr0 (M_b := (1 : R)) (b := fun _ => (1 : R))
    (fun _ => by grind) hstep i

/-- **Theorem 1.10 (`dobrushin_inverse_unique`).**
Uniqueness of the Dobrushin Green's matrix `(I - C)^{-1}` when `rowSum C <= α < 1`. -/
theorem dobrushin_inverse_unique {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} {C D1 D2 : Fin n → Fin n → R} {α : R}
    (hC : ∀ i j, 0 ≤ C i j) (hα1 : α < 1) (hrow : ∀ i, rowSum C i ≤ α)
    (h1 : ∀ i j, D1 i j = matId n i j + matMul C D1 i j)
    (h2 : ∀ i j, D2 i j = matId n i j + matMul C D2 i j)
    (i j : Fin n) : D1 i j = D2 i j := by
  let d : Fin n → R := fun k => absR (D1 k j - D2 k j)
  have hd0 : ∀ k, 0 ≤ d k := fun k => absR_nonneg _
  have hstep : ∀ k, d k ≤ matVec C d k := by
    intro k
    have hdiff : D1 k j - D2 k j = sumFin n (fun l => C k l * (D1 l j - D2 l j)) := by
      rw [h1 k j, h2 k j]
      unfold matMul
      have hsub : sumFin n (fun l => C k l * D1 l j) - sumFin n (fun l => C k l * D2 l j) =
          sumFin n (fun l => C k l * (D1 l j - D2 l j)) := by
        rw [← sumFin_sub]
        apply sumFin_congr; intro l; grind
      grind
    unfold d matVec
    rw [hdiff]
    have habs := absR_sumFin_le (fun l => C k l * (D1 l j - D2 l j))
    have hterm : ∀ l, absR (C k l * (D1 l j - D2 l j)) ≤ C k l * absR (D1 l j - D2 l j) := by
      intro l
      rw [absR_le_iff]
      have hA := mul_le_mul_left_nonneg (hC k l) (le_absR (D1 l j - D2 l j))
      have hB := mul_le_mul_left_nonneg (hC k l) (neg_le_absR (D1 l j - D2 l j))
      grind
    have hmono := sumFin_mono hterm
    grind
  have hzero := dobrushin_uniqueness_zero_mismatch hC hα1 hrow hd0 hstep i
  unfold d absR at hzero
  split at hzero <;> grind

/-- **Theorem 1.11 (`dobrushin_observable_tv_contraction`).**
Exact Dobrushin Total-Variation / Oscillation Contraction Theorem:
if `D >= 0` satisfies both `D = I + D C` and `D = I + C D`, and `d_i <= (C d)_i + b_i`
with `b_j <= M_b` and site oscillations `δ_i >= 0`, then
`∑_i δ_i d_i <= ∑_{i,j} δ_i D_{ij} b_j <= (∑_i δ_i) M_b / (1 - α)`. -/
theorem dobrushin_observable_tv_contraction {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} {C D : Fin n → Fin n → R} {α M_b : R}
    (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ i j, 0 ≤ D i j)
    (hα1 : α < 1) (hrow : ∀ i, rowSum C i ≤ α)
    (hresL : ∀ i j, D i j = matId n i j + matMul D C i j)
    (hresR : ∀ i j, D i j = matId n i j + matMul C D i j)
    {d b δ : Fin n → R} (hδ : ∀ i, 0 ≤ δ i) (hMb : 0 ≤ M_b)
    (hb : ∀ j, b j ≤ M_b)
    (hstep : ∀ i, d i ≤ matVec C d i + b i) :
    sumFin n (fun i => δ i * d i) ≤
      sumFin n (fun i => δ i * matVec D b i) ∧
    sumFin n (fun i => δ i * matVec D b i) ≤
      sumFin n δ * (M_b / (1 - α)) := by
  have hpt : ∀ i, d i ≤ matVec D b i := by
    intro i
    have h1 : matVec D d i ≤ matVec D (fun k => matVec C d k + b k) i :=
      matVec_mono hD hstep i
    rw [matVec_add, ← matVec_mul] at h1
    have h2 : matVec D d i = d i + matVec (matMul D C) d i := by
      unfold matVec
      have h3 : (fun k => D i k * d k) =
          (fun k => matId n i k * d k + matMul D C i k * d k) := by
        funext k; rw [hresL i k]; grind
      rw [h3, sumFin_add]
      have hid := matVec_id d i
      unfold matVec at hid
      rw [hid]
    grind
  constructor
  · apply sumFin_mono
    intro i
    exact mul_le_mul_left_nonneg (hδ i) (hpt i)
  · have hrowD : ∀ i, rowSum D i ≤ 1 / (1 - α) :=
      dobrushin_neumann_inverse_rowsum hC hD hα1 hrow hresR
    have h2 : sumFin n (fun i => δ i * matVec D b i) ≤
        sumFin n (fun i => δ i * (M_b / (1 - α))) := by
      apply sumFin_mono
      intro i
      have hDb : matVec D b i ≤ rowSum D i * M_b := by
        have hm := matVec_mono hD hb i
        have hc : matVec D (fun _ => M_b) i = rowSum D i * M_b := by
          unfold matVec rowSum; exact sumFin_smul_right _ M_b
        grind
      have hrm := mul_le_mul_right_nonneg (hrowD i) hMb
      have hDb2 : matVec D b i ≤ M_b / (1 - α) := by grind
      exact mul_le_mul_left_nonneg (hδ i) hDb2
    rw [sumFin_smul_right] at h2
    exact h2

/-- Total variation distance `TV(μ, ν) = (1/2) ∑_x |μ(x) - ν(x)|` on `Fin m`. -/
def tvDist {R : Type} [Lean.Grind.Field R] [LE R] [DecidableRel (LE.le (α := R))]
    {m : Nat} (μ ν : Fin m → R) : R :=
  sumFin m (fun x => absR (μ x - ν x)) / (1 + 1)

/-- **Theorem 1.12 (`tv_oscillation_expectation_bound`).**
Total-variation–oscillation inequality on any finite state space `Fin m`:
if `∑ μ = ∑ ν = 1` and `m_min <= f(x) <= m_max`, then
`|∑_x (μ(x) - ν(x)) f(x)| <= TV(μ, ν) * (m_max - m_min)`. -/
theorem tv_oscillation_expectation_bound {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {m : Nat} {μ ν f : Fin m → R} {m_min m_max : R}
    (hμ : sumFin m μ = 1) (hν : sumFin m ν = 1)
    (hf : ∀ x, m_min ≤ f x ∧ f x ≤ m_max) :
    absR (sumFin m (fun x => (μ x - ν x) * f x)) ≤
      tvDist μ ν * (m_max - m_min) := by
  let mid : R := (m_min + m_max) / (1 + 1)
  let rad : R := (m_max - m_min) / (1 + 1)
  have h2pos : (0 : R) < 1 + 1 := by grind
  have h2ne : (1 : R) + 1 ≠ 0 := by grind
  have hinv0 : (0 : R) ≤ ((1 : R) + 1)⁻¹ := by
    have := inv_pos_of_pos h2pos; grind
  have hshift : sumFin m (fun x => (μ x - ν x) * f x) =
      sumFin m (fun x => (μ x - ν x) * (f x - mid)) := by
    have hzero : sumFin m (fun x => (μ x - ν x) * mid) = 0 := by
      rw [sumFin_smul_right, sumFin_sub, hμ, hν]; grind
    have hsplit : sumFin m (fun x => (μ x - ν x) * (f x - mid)) =
        sumFin m (fun x => (μ x - ν x) * f x) - sumFin m (fun x => (μ x - ν x) * mid) := by
      rw [← sumFin_sub]
      apply sumFin_congr; intro x; grind
    grind
  rw [hshift]
  have habs := absR_sumFin_le (fun x => (μ x - ν x) * (f x - mid))
  have hterm : ∀ x, absR ((μ x - ν x) * (f x - mid)) ≤ absR (μ x - ν x) * rad := by
    intro x
    have hfx := hf x
    have hfbound : -rad ≤ f x - mid ∧ f x - mid ≤ rad := by
      have h1 : (1 + 1) * (f x - mid) ≤ m_max - m_min := by
        unfold mid; grind
      have h2 : -(m_max - m_min) ≤ (1 + 1) * (f x - mid) := by
        unfold mid; grind
      have h1' := div_le_div_of_pos h1 h2pos
      have h2' := div_le_div_of_pos h2 h2pos
      unfold rad
      grind
    rw [absR_le_iff]
    by_cases hsign : 0 ≤ μ x - ν x
    · have habs_eq : absR (μ x - ν x) = μ x - ν x := by unfold absR; simp only [hsign, ↓reduceIte]
      rw [habs_eq]
      have h1 := mul_le_mul_left_nonneg hsign hfbound.2
      have h2 := mul_le_mul_left_nonneg hsign hfbound.1
      grind
    · have hneg : 0 ≤ -(μ x - ν x) := by grind
      have habs_eq : absR (μ x - ν x) = -(μ x - ν x) := by unfold absR; simp only [hsign, ↓reduceIte]
      rw [habs_eq]
      have h1 := mul_le_mul_left_nonneg hneg hfbound.2
      have h2 := mul_le_mul_left_nonneg hneg hfbound.1
      grind
  have hmono := sumFin_mono hterm
  rw [sumFin_smul_right] at hmono
  unfold tvDist rad at *
  have heq : sumFin m (fun x => absR (μ x - ν x)) * ((m_max - m_min) / (1 + 1)) =
      sumFin m (fun x => absR (μ x - ν x)) / (1 + 1) * (m_max - m_min) := by grind
  grind

/-- Helper hybrid configuration: agrees with `ω'` on coordinates `< k` and with `ω` on `>= k`. -/
def hybridConfig {Ω : Type} {n : Nat} (ω ω' : Fin n → Ω) (k : Nat) (i : Fin n) : Ω :=
  if i.val < k then ω' i else ω i

/-- **Theorem 1.13 (`telescoping_path_oscillation_bound`).**
Site-by-site telescoping path interpolation on product configuration spaces `Ω^n`:
any observable `f` with single-site oscillation bounds `δ_i >= 0` satisfies
`|f(ω) - f(ω')| <= ∑_i δ_i * 1_{ω_i ≠ ω'_i}`. -/
theorem telescoping_path_oscillation_bound {R Ω : Type} [DecidableEq Ω]
    [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n : Nat} (f : (Fin n → Ω) → R) (δ : Fin n → R)
    (hosc : ∀ (i : Fin n) (σ σ' : Fin n → Ω),
      (∀ j, j ≠ i → σ j = σ' j) → absR (f σ - f σ') ≤ δ i)
    (ω ω' : Fin n → Ω) :
    absR (f ω - f ω') ≤
      sumFin n (fun i => if ω i = ω' i then 0 else δ i) := by
  have htele : ∀ (m : Nat) (hm : m ≤ n),
      absR (f (hybridConfig ω ω' 0) - f (hybridConfig ω ω' m)) ≤
        sumFin m (fun i : Fin m =>
          let i' : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
          if ω i' = ω' i' then 0 else δ i') := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [sumFin]
      have hzero : f (hybridConfig ω ω' 0) - f (hybridConfig ω ω' 0) = 0 := by grind
      rw [hzero, absR_zero]
      grind
    | succ k ih =>
      intro hk
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have hih := ih hk_le
      let idx : Fin n := ⟨k, hk⟩
      have hstep : absR (f (hybridConfig ω ω' k) - f (hybridConfig ω ω' (k + 1))) ≤
          if ω idx = ω' idx then 0 else δ idx := by
        by_cases heq : ω idx = ω' idx
        · simp only [heq, ↓reduceIte]
          have hcfg : hybridConfig ω ω' k = hybridConfig ω ω' (k + 1) := by
            funext j
            unfold hybridConfig
            by_cases hjk : j.val < k
            · have hjk1 : j.val < k + 1 := by omega
              simp only [hjk, hjk1, ↓reduceIte]
            · by_cases hjeq : j.val = k
              · have hjidx : j = idx := Fin.ext hjeq
                subst hjidx
                simp only [hjk, ↓reduceIte, heq]
                split <;> rfl
              · have hjk1 : ¬(j.val < k + 1) := by omega
                simp only [hjk, hjk1, ↓reduceIte]
          rw [hcfg]
          have hzero : f (hybridConfig ω ω' (k + 1)) - f (hybridConfig ω ω' (k + 1)) = 0 := by grind
          rw [hzero, absR_zero]
          grind
        · simp only [heq, ↓reduceIte]
          apply hosc idx
          intro j hj
          unfold hybridConfig
          have hjval : j.val ≠ k := fun h => hj (Fin.ext h)
          by_cases hjk : j.val < k
          · have hjk1 : j.val < k + 1 := by omega
            simp only [hjk, hjk1, ↓reduceIte]
          · have hjk1 : ¬(j.val < k + 1) := by omega
            simp only [hjk, hjk1, ↓reduceIte]
      have htri := absR_add_le
        (f (hybridConfig ω ω' 0) - f (hybridConfig ω ω' k))
        (f (hybridConfig ω ω' k) - f (hybridConfig ω ω' (k + 1)))
      have hsimp : (f (hybridConfig ω ω' 0) - f (hybridConfig ω ω' k)) +
          (f (hybridConfig ω ω' k) - f (hybridConfig ω ω' (k + 1))) =
          f (hybridConfig ω ω' 0) - f (hybridConfig ω ω' (k + 1)) := by grind
      rw [hsimp] at htri
      simp only [sumFin]
      have hcongr : sumFin k (fun i : Fin k =>
          if ω ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩ =
             ω' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩
          then (0 : R) else δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩) =
        sumFin k (fun i : Fin k =>
          if ω ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt hk⟩ =
             ω' ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt hk⟩
          then (0 : R) else δ ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt hk⟩) := by
        apply sumFin_congr; intro i; rfl
      rw [← hcongr]
      grind
  have hfull := htele n (Nat.le_refl n)
  have h0 : hybridConfig ω ω' 0 = ω := by
    funext i; unfold hybridConfig; simp only [Nat.not_lt_zero, ↓reduceIte]
  have hn : hybridConfig ω ω' n = ω' := by
    funext i; unfold hybridConfig; simp only [i.isLt, ↓reduceIte]
  rw [h0, hn] at hfull
  have hcongr : sumFin n (fun i : Fin n =>
      if ω ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl n)⟩ =
         ω' ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl n)⟩
      then (0 : R) else δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl n)⟩) =
    sumFin n (fun i => if ω i = ω' i then 0 else δ i) := by
    apply sumFin_congr; intro i; rfl
  rw [hcongr] at hfull
  exact hfull

/-- **Theorem 1.14 (`coupling_expectation_oscillation_bound`).**
Integrating the telescoping oscillation bound over any finite coupling `π >= 0`
of `(ω_s, ω'_s)` yields `|∑_s π_s (f(ω_s) - f(ω'_s))| <= ∑_i δ_i P_π(ω_i ≠ ω'_i)`. -/
theorem coupling_expectation_oscillation_bound {R Ω : Type} [DecidableEq Ω]
    [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    [DecidableRel (LE.le (α := R))]
    {n m : Nat} (f : (Fin n → Ω) → R) (δ : Fin n → R)
    (hosc : ∀ (i : Fin n) (σ σ' : Fin n → Ω),
      (∀ j, j ≠ i → σ j = σ' j) → absR (f σ - f σ') ≤ δ i)
    (π : Fin m → R) (hπ : ∀ s, 0 ≤ π s)
    (cfg1 cfg2 : Fin m → (Fin n → Ω)) :
    absR (sumFin m (fun s => π s * (f (cfg1 s) - f (cfg2 s)))) ≤
      sumFin n (fun i => δ i * sumFin m (fun s => if cfg1 s i = cfg2 s i then 0 else π s)) := by
  have habs := absR_sumFin_le (fun s => π s * (f (cfg1 s) - f (cfg2 s)))
  have hterm : ∀ s, absR (π s * (f (cfg1 s) - f (cfg2 s))) ≤
      π s * sumFin n (fun i => if cfg1 s i = cfg2 s i then 0 else δ i) := by
    intro s
    have htele := telescoping_path_oscillation_bound f δ hosc (cfg1 s) (cfg2 s)
    have hmul : absR (π s * (f (cfg1 s) - f (cfg2 s))) ≤
        π s * absR (f (cfg1 s) - f (cfg2 s)) := by
      rw [absR_le_iff]
      have hA := mul_le_mul_left_nonneg (hπ s) (le_absR (f (cfg1 s) - f (cfg2 s)))
      have hB := mul_le_mul_left_nonneg (hπ s) (neg_le_absR (f (cfg1 s) - f (cfg2 s)))
      grind
    have hmul2 := mul_le_mul_left_nonneg (hπ s) htele
    grind
  have hmono := sumFin_mono hterm
  have hrewrite : sumFin m (fun s => π s * sumFin n (fun i => if cfg1 s i = cfg2 s i then 0 else δ i)) =
      sumFin n (fun i => δ i * sumFin m (fun s => if cfg1 s i = cfg2 s i then 0 else π s)) := by
    have h1 : sumFin m (fun s => π s * sumFin n (fun i => if cfg1 s i = cfg2 s i then 0 else δ i)) =
        sumFin m (fun s => sumFin n (fun i => π s * (if cfg1 s i = cfg2 s i then 0 else δ i))) := by
      apply sumFin_congr; intro s; rw [sumFin_smul_left]
    rw [h1, sumFin_swap]
    apply sumFin_congr; intro i
    rw [← sumFin_smul_left]
    apply sumFin_congr; intro s
    by_cases h : cfg1 s i = cfg2 s i
    · simp only [h, ↓reduceIte]; grind
    · simp only [h, ↓reduceIte]; grind
  grind

/-- **Theorem 1.15 (`dobrushin_gibbs_fixed_point_comparison`).**
Derivation of Dobrushin's linear comparison inequality `d_i <= (C d)_i + b_i`
from a finite Dobrushin-coupled Gibbs-sampler fixed point `π`: if `π >= 0`
has total mass `∑_s π_s = 1`, `d_j = ∑_s π_s 1_{ω_s(j) ≠ ω'_s(j)}`, and at
each site `i` the coupled single-site Gibbs update obeys
`d_i <= ∑_s π_s (∑_j C_{ij} 1_{ω_s(j) ≠ ω'_s(j)} + b_i)`, then
`d_i <= (C d)_i + b_i` for every site `i`. -/
theorem dobrushin_gibbs_fixed_point_comparison {R Ω : Type} [DecidableEq Ω]
    [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {n m : Nat} (C : Fin n → Fin n → R) (b : Fin n → R)
    (π : Fin m → R) (hπ1 : sumFin m π = 1)
    (cfg1 cfg2 : Fin m → (Fin n → Ω))
    (d : Fin n → R)
    (hd : ∀ j, d j = sumFin m (fun s => if cfg1 s j = cfg2 s j then 0 else π s))
    (hfp : ∀ i, d i ≤ sumFin m (fun s =>
      π s * (sumFin n (fun j => if cfg1 s j = cfg2 s j then 0 else C i j) + b i))) :
    ∀ i, d i ≤ matVec C d i + b i := by
  intro i
  have hrew : sumFin m (fun s =>
      π s * (sumFin n (fun j => if cfg1 s j = cfg2 s j then 0 else C i j) + b i)) =
      matVec C d i + b i := by
    have hsplit : sumFin m (fun s =>
        π s * (sumFin n (fun j => if cfg1 s j = cfg2 s j then 0 else C i j) + b i)) =
        sumFin m (fun s => π s * sumFin n (fun j => if cfg1 s j = cfg2 s j then 0 else C i j)) +
        sumFin m (fun s => π s * b i) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro s; grind
    rw [hsplit, sumFin_smul_right, hπ1]
    have hswap : sumFin m (fun s => π s * sumFin n (fun j => if cfg1 s j = cfg2 s j then 0 else C i j)) =
        matVec C d i := by
      have h1 : sumFin m (fun s => π s * sumFin n (fun j => if cfg1 s j = cfg2 s j then 0 else C i j)) =
          sumFin m (fun s => sumFin n (fun j => π s * (if cfg1 s j = cfg2 s j then 0 else C i j))) := by
        apply sumFin_congr; intro s; rw [sumFin_smul_left]
      rw [h1, sumFin_swap]
      unfold matVec
      apply sumFin_congr; intro j
      rw [hd j, ← sumFin_smul_left]
      apply sumFin_congr; intro s
      by_cases h : cfg1 s j = cfg2 s j
      · simp only [h, ↓reduceIte]; grind
      · simp only [h, ↓reduceIte]; grind
    rw [hswap]; grind
  rw [← hrew]
  exact hfp i

end DobrushinSSMV2
