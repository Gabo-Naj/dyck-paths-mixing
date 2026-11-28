/-
Weighted-Motzkin (occupancy) formalism of paper Appendix `app:gap`
(§`app:sectors` and §`app:heatbath`).

This file sets up the occupancy spaces `E_{h,L}` of `eq:EhL`, the weights `w` of
`eq:weights`, the native exchange form `eq:native` and the heat-bath form, and
proves the first-return decomposition at height one, together with the scalar
fiber inequalities and the structural lemmas underlying the native-vs-heat-bath
comparison (Lemma `lem:heatbath`).

Lemma `lem:heatbath` is `nativeForm_ge_heatBath`.  The route is:
the pair decomposition `nativeForm_eq_sum_pairs`; the local (single-state)
contributions `hbLocal` and `natLocal`; the classification of the `(i,j)`-fibers
(`fiber_le`), which uses the up-set structure of a fiber (`isMotzkin_fiber_mono`,
via `mPartial_fiber_shift` and `moveLegal_up`) to show that a fiber is a single
state, a pair of *adjacent* states, or the full three-state fiber
`(0,2), (1,1), (2,0)`; the corresponding comparisons `fiber_le_singleton`,
`fiber_le_pair` and `fiber_le_triple` (the last one being `heatBath_three`); and
the aggregation `sum_le_of_fiber` over the fibers of a pair.  Every edge of a
fiber turns out to have native conductance exactly `4W`, where `W` is the
background weight `bgWeight` of the frozen coordinates.  Nothing in this file is
admitted or assumed; every result below is fully proved.

NOTES on deviations from the paper's notation.

* The paper writes both forms against the *normalised* measure
  `μ_{h,L} = w / Z_{h,L}`.  Here both `nativeForm` and `heatBathForm` are
  built from the *unnormalised* weights `w`; every quantity below is
  therefore exactly `Z_{h,L}` times the paper's, so all the inequalities
  proved here are equivalent to the paper's statements.

* The paper indexes the constraint of `eq:EhL` by `1 ≤ k ≤ L`.  Here
  `mPartial h c k` denotes `h + Σ_{i < k} (c i − 1)`, so the constraint is
  `0 ≤ mPartial h c k` for `k ≤ L` (the value at `k = 0` is `h ≥ 0`, which is
  automatic, so the two formulations agree).

* `mPartial` is *defined* by recursion on `k` (cheap to compute with) and the
  closed form `h + Σ_{i < k} (c i − 1)` of `eq:EhL` is proved as
  `mPartial_eq_sum`.

* Occupancies take values in `Fin 3`, i.e. in `{0,1,2}`.
-/
import Mathlib.Tactic

namespace DyckCert

open Finset

/-! ## Partial heights -/

/-- Running height of an occupancy path after its first `k` coordinates,
started at height `h`.  See `mPartial_eq_sum` for the closed form
`h + Σ_{i < k} (c i − 1)` of `eq:EhL`. -/
def mPartial (h : ℕ) {L : ℕ} (c : Fin L → Fin 3) : ℕ → ℤ
  | 0 => (h : ℤ)
  | (k + 1) => mPartial h c k + if hk : k < L then (((c ⟨k, hk⟩ : ℕ) : ℤ) - 1) else 0

@[simp] theorem mPartial_zero (h : ℕ) {L : ℕ} (c : Fin L → Fin 3) :
    mPartial h c 0 = (h : ℤ) := rfl

theorem mPartial_succ_of_lt (h : ℕ) {L : ℕ} (c : Fin L → Fin 3) {k : ℕ} (hk : k < L) :
    mPartial h c (k + 1) = mPartial h c k + (((c ⟨k, hk⟩ : ℕ) : ℤ) - 1) := by
  simp [mPartial, hk]

theorem mPartial_succ_of_ge (h : ℕ) {L : ℕ} (c : Fin L → Fin 3) {k : ℕ} (hk : L ≤ k) :
    mPartial h c (k + 1) = mPartial h c k := by
  simp [mPartial, Nat.not_lt.mpr hk]

/-- Beyond the end of the word the running height is constant. -/
theorem mPartial_of_ge (h : ℕ) {L : ℕ} (c : Fin L → Fin 3) {k : ℕ} (hk : L ≤ k) :
    mPartial h c k = mPartial h c L := by
  induction k with
  | zero =>
      have hL : L = 0 := Nat.le_zero.mp hk
      subst hL; rfl
  | succ n ih =>
      rcases Nat.lt_or_ge n L with hn | hn
      · have : n + 1 = L := by omega
        rw [this]
      · rw [mPartial_succ_of_ge h c hn, ih hn]

/-- The closed form of `eq:EhL`: `mPartial h c k = h + Σ_{i < k} (c i − 1)`. -/
theorem mPartial_eq_sum (h : ℕ) {L : ℕ} (c : Fin L → Fin 3) (k : ℕ) :
    mPartial h c k
      = (h : ℤ) + ∑ i ∈ univ.filter (fun i : Fin L => (i : ℕ) < k),
          (((c i : ℕ) : ℤ) - 1) := by
  induction k with
  | zero => simp [mPartial]
  | succ n ih =>
      rcases Nat.lt_or_ge n L with hn | hn
      · have hins : univ.filter (fun i : Fin L => (i : ℕ) < n + 1)
            = insert (⟨n, hn⟩ : Fin L) (univ.filter (fun i : Fin L => (i : ℕ) < n)) := by
          ext i
          simp [Fin.ext_iff]
          omega
        have hnot : (⟨n, hn⟩ : Fin L) ∉ univ.filter (fun i : Fin L => (i : ℕ) < n) := by
          simp
        rw [mPartial_succ_of_lt h c hn, ih, hins, Finset.sum_insert hnot]
        ring
      · have hset : univ.filter (fun i : Fin L => (i : ℕ) < n + 1)
            = univ.filter (fun i : Fin L => (i : ℕ) < n) := by
          ext i
          have := i.isLt
          simp
          omega
        rw [mPartial_succ_of_ge h c hn, ih, hset]

/-! ## The occupancy spaces `E_{h,L}` -/

/-- The two constraints of `eq:EhL`: all partial heights are nonnegative and the
final height is zero. -/
def IsMotzkin (h : ℕ) {L : ℕ} (c : Fin L → Fin 3) : Prop :=
  (∀ k, k ≤ L → 0 ≤ mPartial h c k) ∧ mPartial h c L = 0

instance (h : ℕ) {L : ℕ} : DecidablePred (fun c : Fin L → Fin 3 => IsMotzkin h c) :=
  fun c => inferInstanceAs (Decidable ((∀ k, k ≤ L → 0 ≤ mPartial h c k) ∧ _))

/-- The occupancy space `E_{h,L}` of `eq:EhL`. -/
def MotzkinState (h L : ℕ) : Type := {c : Fin L → Fin 3 // IsMotzkin h c}

namespace MotzkinState

instance (h L : ℕ) : DecidableEq (MotzkinState h L) :=
  fun _ _ => decidable_of_iff _ Subtype.ext_iff.symm

instance (h L : ℕ) : Fintype (MotzkinState h L) :=
  Subtype.fintype _

/-- The occupancy vector underlying a state. -/
def val {h L : ℕ} (x : MotzkinState h L) : Fin L → Fin 3 := x.1

@[ext] theorem ext {h L : ℕ} {x y : MotzkinState h L} (hxy : x.val = y.val) : x = y :=
  Subtype.ext hxy

theorem nonneg {h L : ℕ} (x : MotzkinState h L) (k : ℕ) : 0 ≤ mPartial h x.val k := by
  rcases Nat.lt_or_ge k L with hk | hk
  · exact x.2.1 k hk.le
  · rw [mPartial_of_ge h x.val hk]; exact x.2.1 L le_rfl

theorem final {h L : ℕ} (x : MotzkinState h L) : mPartial h x.val L = 0 := x.2.2

end MotzkinState

/-! ## Weights -/

/-- The weight `w(c) = ∏ᵢ C(2, cᵢ)` of `eq:weights`: `2` at entries equal to `1`,
`1` at entries `0` and `2`. -/
def mWeight {L : ℕ} (c : Fin L → Fin 3) : ℕ := ∏ i, Nat.choose 2 (c i : ℕ)

theorem mWeight_pos {L : ℕ} (c : Fin L → Fin 3) : 0 < mWeight c :=
  Finset.prod_pos fun i _ => Nat.choose_pos (Fin.is_le (c i))

/-- Real-valued weight, used in the quadratic forms. -/
def w {h L : ℕ} (x : MotzkinState h L) : ℝ := (mWeight x.val : ℝ)

theorem w_pos {h L : ℕ} (x : MotzkinState h L) : 0 < w x := by
  simpa [w] using (Nat.cast_pos (α := ℝ)).2 (mWeight_pos x.val)

theorem w_nonneg {h L : ℕ} (x : MotzkinState h L) : 0 ≤ w x := (w_pos x).le

/-! ## The exchange move `c ↦ c − eᵢ + eⱼ` -/

/-- Truncated predecessor on `{0,1,2}`. -/
def fpred (a : Fin 3) : Fin 3 := ⟨(a : ℕ) - 1, by have := a.isLt; omega⟩

/-- Truncated successor on `{0,1,2}`. -/
def fsucc (a : Fin 3) : Fin 3 := ⟨min ((a : ℕ) + 1) 2, by have := a.isLt; omega⟩

@[simp] theorem fpred_val (a : Fin 3) : ((fpred a : Fin 3) : ℕ) = (a : ℕ) - 1 := rfl
@[simp] theorem fsucc_val (a : Fin 3) : ((fsucc a : Fin 3) : ℕ) = min ((a : ℕ) + 1) 2 := rfl

/-- The occupancy `c − eᵢ + eⱼ` of `eq:native`.  Outside the range where the move is
arithmetically meaningful (`c i ≥ 1` and `c j ≤ 1`) the entries are truncated;
this is harmless because the rate `c i (2 − c j)` vanishes there. -/
def moveFun {L : ℕ} (c : Fin L → Fin 3) (i j : Fin L) : Fin L → Fin 3 :=
  fun k => if k = i then fpred (c i) else if k = j then fsucc (c j) else c k

@[simp] theorem moveFun_self {L : ℕ} (c : Fin L → Fin 3) (i j : Fin L) :
    moveFun c i j i = fpred (c i) := by simp [moveFun]

theorem moveFun_other {L : ℕ} (c : Fin L → Fin 3) {i j : Fin L} (hij : i ≠ j) :
    moveFun c i j j = fsucc (c j) := by simp [moveFun, hij.symm]

theorem moveFun_ne {L : ℕ} (c : Fin L → Fin 3) {i j k : Fin L} (hi : k ≠ i) (hj : k ≠ j) :
    moveFun c i j k = c k := by simp [moveFun, hi, hj]

/-- Legality of the move `c ↦ c − eᵢ + eⱼ`: the indices differ and the target is
again an occupancy vector. -/
def MoveLegal (h : ℕ) {L : ℕ} (c : Fin L → Fin 3) (i j : Fin L) : Prop :=
  i ≠ j ∧ IsMotzkin h (moveFun c i j)

instance (h : ℕ) {L : ℕ} (c : Fin L → Fin 3) (i j : Fin L) :
    Decidable (MoveLegal h c i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ _))

/-- The exchange rate `cᵢ (2 − cⱼ)` of `eq:native`. -/
def mRate {L : ℕ} (c : Fin L → Fin 3) (i j : Fin L) : ℝ :=
  ((c i : ℕ) : ℝ) * (2 - ((c j : ℕ) : ℝ))

theorem mRate_nonneg {L : ℕ} (c : Fin L → Fin 3) (i j : Fin L) : 0 ≤ mRate c i j := by
  have hj : ((c j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Fin.is_le (c j)
  have hi : (0 : ℝ) ≤ ((c i : ℕ) : ℝ) := by positivity
  exact mul_nonneg hi (by linarith)

/-- One directed summand of the native exchange form `eq:native`. -/
def nativeTerm {h L : ℕ} (f : MotzkinState h L → ℝ) (x : MotzkinState h L) (i j : Fin L) : ℝ :=
  if hij : MoveLegal h x.val i j then
    w x * mRate x.val i j * (f x - f ⟨moveFun x.val i j, hij.2⟩) ^ 2
  else 0

theorem nativeTerm_nonneg {h L : ℕ} (f : MotzkinState h L → ℝ) (x : MotzkinState h L)
    (i j : Fin L) : 0 ≤ nativeTerm f x i j := by
  unfold nativeTerm
  split
  · exact mul_nonneg (mul_nonneg (w_nonneg x) (mRate_nonneg _ _ _)) (sq_nonneg _)
  · exact le_rfl

/-- The native exchange form `eq:native`, against the unnormalised weights `w`. -/
noncomputable def nativeForm (h L : ℕ) (f : MotzkinState h L → ℝ) : ℝ :=
  (1 / 2) * ∑ x : MotzkinState h L, ∑ i : Fin L, ∑ j : Fin L, nativeTerm f x i j

/-! ## Fibers and the heat-bath form -/

/-- Two states lie on the same `(i,j)`-fiber when they agree off `{i,j}` and have
the same value of `cᵢ + cⱼ`. -/
def SameFiber {h L : ℕ} (i j : Fin L) (x y : MotzkinState h L) : Prop :=
  (∀ k, k ≠ i → k ≠ j → y.val k = x.val k) ∧
    ((y.val i : ℕ) + (y.val j : ℕ) = (x.val i : ℕ) + (x.val j : ℕ))

instance {h L : ℕ} (i j : Fin L) (x y : MotzkinState h L) : Decidable (SameFiber i j x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The `(i,j)`-fiber through `x`. -/
def fiber {h L : ℕ} (i j : Fin L) (x : MotzkinState h L) : Finset (MotzkinState h L) :=
  univ.filter (fun y => SameFiber i j x y)

theorem self_mem_fiber {h L : ℕ} (i j : Fin L) (x : MotzkinState h L) : x ∈ fiber i j x := by
  simp [fiber, SameFiber]

theorem sameFiber_symm {h L : ℕ} {i j : Fin L} {x y : MotzkinState h L}
    (hxy : SameFiber i j x y) : SameFiber i j y x :=
  ⟨fun k hi hj => (hxy.1 k hi hj).symm, hxy.2.symm⟩

theorem sameFiber_trans {h L : ℕ} {i j : Fin L} {x y z : MotzkinState h L}
    (hxy : SameFiber i j x y) (hyz : SameFiber i j y z) : SameFiber i j x z :=
  ⟨fun k hi hj => (hyz.1 k hi hj).trans (hxy.1 k hi hj), hyz.2.trans hxy.2⟩

/-- Fibers through equivalent points coincide. -/
theorem fiber_eq_of_sameFiber {h L : ℕ} {i j : Fin L} {x y : MotzkinState h L}
    (hxy : SameFiber i j x y) : fiber i j x = fiber i j y := by
  ext z
  simp only [fiber, mem_filter, mem_univ, true_and]
  exact ⟨fun hz => sameFiber_trans (sameFiber_symm hxy) hz,
         fun hz => sameFiber_trans hxy hz⟩

theorem mem_fiber_iff {h L : ℕ} {i j : Fin L} {x y : MotzkinState h L} :
    y ∈ fiber i j x ↔ SameFiber i j x y := by simp [fiber]

/-- Total weight of the `(i,j)`-fiber through `x`. -/
noncomputable def fiberWeight {h L : ℕ} (i j : Fin L) (x : MotzkinState h L) : ℝ :=
  ∑ y ∈ fiber i j x, w y

theorem fiberWeight_pos {h L : ℕ} (i j : Fin L) (x : MotzkinState h L) :
    0 < fiberWeight i j x :=
  Finset.sum_pos' (fun y _ => w_nonneg y) ⟨x, self_mem_fiber i j x, w_pos x⟩

/-- The heat-bath energy of the pair `(i,j)`: `E_μ[Var(f | fiber)]`, written in the
standard pair form `Σ_F Σ_{x,y ∈ F} μ(x)μ(y)/μ(F) · (f x − f y)²` and against the
unnormalised weights. -/
noncomputable def heatBathPair {h L : ℕ} (i j : Fin L) (f : MotzkinState h L → ℝ) : ℝ :=
  (1 / 2) * ∑ x : MotzkinState h L, ∑ y ∈ fiber i j x,
    w x * w y / fiberWeight i j x * (f x - f y) ^ 2

theorem heatBathPair_nonneg {h L : ℕ} (i j : Fin L) (f : MotzkinState h L → ℝ) :
    0 ≤ heatBathPair i j f := by
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  exact mul_nonneg
    (div_nonneg (mul_nonneg (w_nonneg x) (w_nonneg y)) (fiberWeight_pos i j x).le)
    (sq_nonneg _)

/-- The heat-bath form `Q_{h,L} = Σ_{i<j} (I − E_{ij})`. -/
noncomputable def heatBathForm (h L : ℕ) (f : MotzkinState h L → ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => i < j), heatBathPair i j f

/-! ## The first-return decomposition at height one

A height-one occupancy path decomposes at its first return to `0` as `c = A 0 B`. -/

section FirstReturn

variable {L : ℕ}

/-- A height-one occupancy path returns to `0`: the final height is `0`. -/
theorem exists_return (x : MotzkinState 1 L) : ∃ k, mPartial 1 x.val (k + 1) = 0 :=
  ⟨L, by rw [mPartial_of_ge 1 x.val (Nat.le_succ L)]; exact x.final⟩

/-- The length `L` of a height-one occupancy word is positive. -/
theorem pos_len (x : MotzkinState 1 L) : 0 < L := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exfalso
    subst hL
    have := x.final
    simp [mPartial] at this
  · exact hL

/-- The position of the first return to height `0`; this is the index of the
displayed `0` in the decomposition `c = A 0 B`, so it equals `q = |A|`. -/
def firstReturn (x : MotzkinState 1 L) : ℕ := Nat.find (exists_return x)

/-- `q = |A|` in the notation of `c = A 0 B`. -/
def qIndex (x : MotzkinState 1 L) : ℕ := firstReturn x

theorem mPartial_firstReturn_succ (x : MotzkinState 1 L) :
    mPartial 1 x.val (firstReturn x + 1) = 0 := Nat.find_spec (exists_return x)

theorem mPartial_ne_zero_of_lt (x : MotzkinState 1 L) {k : ℕ} (hk : k < firstReturn x) :
    mPartial 1 x.val (k + 1) ≠ 0 := Nat.find_min (exists_return x) hk

/-- All partial heights strictly before the first return are at least `1`. -/
theorem one_le_mPartial_of_le (x : MotzkinState 1 L) {k : ℕ} (hk : k ≤ firstReturn x) :
    1 ≤ mPartial 1 x.val k := by
  cases k with
  | zero => simp
  | succ m =>
      have hne : mPartial 1 x.val (m + 1) ≠ 0 := mPartial_ne_zero_of_lt x (by omega)
      have := x.nonneg (m + 1)
      omega

/-- The first return happens strictly inside the word: `q < L`. -/
theorem firstReturn_lt (x : MotzkinState 1 L) : firstReturn x < L := by
  obtain ⟨m, hm⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := pos_len x; omega⟩
  have hle : firstReturn x ≤ m :=
    Nat.find_le (by rw [← hm]; exact x.final)
  omega

/-- `q < L` in the notation of `c = A 0 B`. -/
theorem qIndex_lt (x : MotzkinState 1 L) : qIndex x < L := firstReturn_lt x

/-- The first return is reached from height exactly `1`. -/
theorem mPartial_firstReturn (x : MotzkinState 1 L) :
    mPartial 1 x.val (firstReturn x) = 1 := by
  have hq : firstReturn x < L := firstReturn_lt x
  have hstep := mPartial_succ_of_lt 1 x.val hq
  have hzero := mPartial_firstReturn_succ x
  have hge := one_le_mPartial_of_le x (le_refl (firstReturn x))
  have hnn : (0 : ℤ) ≤ ((x.val ⟨firstReturn x, hq⟩ : ℕ) : ℤ) := by positivity
  omega

/-- The step at the first return is a down-step: `c_q = 0`, the displayed `0` of
the decomposition `c = A 0 B`. -/
theorem val_firstReturn (x : MotzkinState 1 L) :
    x.val ⟨firstReturn x, firstReturn_lt x⟩ = 0 := by
  have hq : firstReturn x < L := firstReturn_lt x
  have hstep := mPartial_succ_of_lt 1 x.val hq
  have hzero := mPartial_firstReturn_succ x
  have hone := mPartial_firstReturn x
  have : ((x.val ⟨firstReturn x, hq⟩ : ℕ) : ℤ) = 0 := by omega
  have hnat : (x.val ⟨firstReturn x, hq⟩ : ℕ) = 0 := by exact_mod_cast this
  exact Fin.ext hnat

/-- The length of the suffix `B` in `c = A 0 B`: `b = L − 1 − q`. -/
def bIndex (x : MotzkinState 1 L) : ℕ := L - 1 - firstReturn x

theorem qIndex_add_bIndex (x : MotzkinState 1 L) : qIndex x + bIndex x = L - 1 := by
  have := firstReturn_lt x
  simp only [qIndex, bIndex]
  omega

end FirstReturn

/-! ## Scalar fiber inequalities behind Lemma `lem:heatbath` -/

/-- The exact gap on the three-state fiber `(0,2), (1,1), (2,0)` of relative
weights `(1,4,1)`: the native form minus four times the heat-bath form is the
perfect square `(2/3)(ℓ − 2m + r)²`. -/
theorem heatBath_three_identity (l m r : ℝ) :
    (4 * (l - m) ^ 2 + 4 * (m - r) ^ 2)
        - 4 * ((2 / 3) * (l - m) ^ 2 + (1 / 6) * (l - r) ^ 2 + (2 / 3) * (m - r) ^ 2)
      = (2 / 3) * (l - 2 * m + r) ^ 2 := by
  ring

/-- Three-state fiber comparison of Lemma `lem:heatbath`, in normalised form. -/
theorem heatBath_three_scalar (l m r : ℝ) :
    4 * ((2 / 3) * (l - m) ^ 2 + (1 / 6) * (l - r) ^ 2 + (2 / 3) * (m - r) ^ 2)
      ≤ 4 * (l - m) ^ 2 + 4 * (m - r) ^ 2 := by
  nlinarith [sq_nonneg (l - 2 * m + r)]

/-- Three-state fiber comparison of Lemma `lem:heatbath`, with the background weight `W`
of the frozen coordinates carried along: the fiber weights are `(W, 4W, W)` and
the total fiber weight is `6W`. -/
theorem heatBath_three (W l m r : ℝ) (hW : 0 < W) :
    4 * (W * (4 * W) / (6 * W) * (l - m) ^ 2 + W * W / (6 * W) * (l - r) ^ 2
          + (4 * W) * W / (6 * W) * (m - r) ^ 2)
      ≤ 4 * W * (l - m) ^ 2 + 4 * W * (m - r) ^ 2 := by
  have h6 : (6 : ℝ) * W ≠ 0 := by positivity
  have e1 : W * (4 * W) / (6 * W) = (2 / 3) * W := by field_simp; try ring
  have e2 : W * W / (6 * W) = (1 / 6) * W := by field_simp; try ring
  have e3 : (4 * W) * W / (6 * W) = (2 / 3) * W := by field_simp; try ring
  rw [e1, e2, e3]
  nlinarith [sq_nonneg (l - 2 * m + r), hW.le,
             mul_nonneg hW.le (sq_nonneg (l - 2 * m + r))]

/-- Two-state fiber comparison: if the native conductance `N` between two states
of weights `u, v` satisfies `4uv ≤ N(u+v)`, then four times the heat-bath energy
`uv/(u+v)·t` of that fiber is at most the native energy `N·t`. -/
theorem heatBath_two {u v N t : ℝ} (huv : 0 < u + v)
    (hN : 4 * (u * v) ≤ N * (u + v)) (ht : 0 ≤ t) :
    4 * (u * v / (u + v) * t) ≤ N * t := by
  have h : 4 * (u * v) / (u + v) ≤ N := (div_le_iff₀ huv).mpr hN
  calc 4 * (u * v / (u + v) * t) = 4 * (u * v) / (u + v) * t := by ring
    _ ≤ N * t := mul_le_mul_of_nonneg_right h ht

/-- The mixed two-state fibers `{(0,1),(1,0)}` and `{(1,2),(2,1)}` carry weights
`(2W, 2W)` and native conductance `4W`; the comparison is an equality. -/
theorem heatBath_two_mixed (W t : ℝ) (hW : 0 < W) (ht : 0 ≤ t) :
    4 * ((2 * W) * (2 * W) / ((2 * W) + (2 * W)) * t) ≤ 4 * W * t :=
  heatBath_two (by linarith) (by nlinarith) ht

/-- The constrained fibers of pair sum `2` carry weights `(4W, W)` and native
conductance `4W`; four times heat bath is `16W/5 ≤ 4W`. -/
theorem heatBath_two_constrained (W t : ℝ) (hW : 0 < W) (ht : 0 ≤ t) :
    4 * ((4 * W) * W / ((4 * W) + W) * t) ≤ 4 * W * t :=
  heatBath_two (by linarith) (by nlinarith) ht

/-! ## Pair decomposition of the native form -/

/-- The native energy carried by the unordered pair of coordinates `{i,j}`. -/
noncomputable def nativePair {h L : ℕ} (i j : Fin L) (f : MotzkinState h L → ℝ) : ℝ :=
  (1 / 2) * ∑ x : MotzkinState h L, (nativeTerm f x i j + nativeTerm f x j i)

theorem nativePair_nonneg {h L : ℕ} (i j : Fin L) (f : MotzkinState h L → ℝ) :
    0 ≤ nativePair i j f := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => ?_)
  exact add_nonneg (nativeTerm_nonneg f x i j) (nativeTerm_nonneg f x j i)

theorem nativeTerm_diag {h L : ℕ} (f : MotzkinState h L → ℝ) (x : MotzkinState h L)
    (i : Fin L) : nativeTerm f x i i = 0 := by
  unfold nativeTerm
  rw [dif_neg]
  rintro ⟨hne, -⟩
  exact hne rfl

/-- The native form `eq:native` is the sum of its pair energies over unordered pairs. -/
theorem nativeForm_eq_sum_pairs (h L : ℕ) (f : MotzkinState h L → ℝ) :
    nativeForm h L f
      = ∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => i < j), nativePair i j f := by
  classical
  set g : Fin L → Fin L → ℝ := fun i j => ∑ x : MotzkinState h L, nativeTerm f x i j with hg
  have hdiag : ∀ i, g i i = 0 := by
    intro i; simp [hg, nativeTerm_diag]
  have hswap : ∑ x : MotzkinState h L, ∑ i : Fin L, ∑ j : Fin L, nativeTerm f x i j
      = ∑ i : Fin L, ∑ j : Fin L, g i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hpair : ∀ i j : Fin L, nativePair i j f = (1 / 2) * (g i j + g j i) := by
    intro i j; simp [nativePair, hg, Finset.sum_add_distrib]
  have hsplit : ∀ i : Fin L, ∑ j : Fin L, g i j
      = ∑ j ∈ univ.filter (fun j : Fin L => i < j), g i j
        + ∑ j ∈ univ.filter (fun j : Fin L => j < i), g i j := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin L => i < j) (g i)]
    congr 1
    have hset : univ.filter (fun j : Fin L => ¬ i < j)
        = insert i (univ.filter (fun j : Fin L => j < i)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp), hdiag i, zero_add]
  have hlower : ∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => j < i), g i j
      = ∑ j : Fin L, ∑ i ∈ univ.filter (fun i : Fin L => j < i), g i j := by
    refine Finset.sum_comm' ?_
    intro i j
    simp only [mem_filter, mem_univ, true_and]
    tauto
  have hRHS : ∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => i < j), nativePair i j f
      = (1 / 2) * ∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => i < j), (g i j + g j i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hpair i j
  have hsum2 : ∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => i < j), (g i j + g j i)
      = (∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => i < j), g i j)
        + ∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => i < j), g j i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  have hL2 : ∑ i : Fin L, ∑ j : Fin L, g i j
      = (∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => i < j), g i j)
        + ∑ i : Fin L, ∑ j ∈ univ.filter (fun j : Fin L => j < i), g i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsplit i
  rw [nativeForm, hswap, hRHS, hsum2, hL2, hlower]

/-! ## Structure of the fibers -/

/-- Moving `d` units of occupancy from coordinate `j` to the earlier coordinate
`i` raises every partial height strictly inside `(i, j]` by `d` and leaves all
the others unchanged. -/
theorem mPartial_fiber_shift {h L : ℕ} {i j : Fin L} (hij : (i : ℕ) < (j : ℕ))
    {c c' : Fin L → Fin 3} {d : ℤ}
    (hoff : ∀ k, k ≠ i → k ≠ j → c' k = c k)
    (hi : ((c' i : ℕ) : ℤ) = ((c i : ℕ) : ℤ) + d)
    (hj : ((c' j : ℕ) : ℤ) = ((c j : ℕ) : ℤ) - d) (k : ℕ) :
    mPartial h c' k
      = mPartial h c k + (if (i : ℕ) < k ∧ k ≤ (j : ℕ) then d else 0) := by
  induction k with
  | zero => simp [mPartial]
  | succ n ih =>
      rcases Nat.lt_or_ge n L with hn | hn
      · rw [mPartial_succ_of_lt h c' hn, mPartial_succ_of_lt h c hn, ih]
        by_cases hni : (⟨n, hn⟩ : Fin L) = i
        · have hn' : n = (i : ℕ) := congrArg Fin.val hni
          rw [hni, hi, if_neg (by omega), if_pos (by omega)]
          ring
        · by_cases hnj : (⟨n, hn⟩ : Fin L) = j
          · have hn' : n = (j : ℕ) := congrArg Fin.val hnj
            rw [hnj, hj, if_pos (by omega), if_neg (by omega)]
            ring
          · have hne1 : n ≠ (i : ℕ) := fun hh => hni (Fin.ext hh)
            have hne2 : n ≠ (j : ℕ) := fun hh => hnj (Fin.ext hh)
            rw [hoff ⟨n, hn⟩ hni hnj]
            by_cases hcond : (i : ℕ) < n ∧ n ≤ (j : ℕ)
            · rw [if_pos hcond, if_pos (by omega)]; ring
            · rw [if_neg hcond, if_neg (by omega)]; ring
      · have hjL := j.isLt
        rw [mPartial_succ_of_ge h c' hn, mPartial_succ_of_ge h c hn, ih,
            if_neg (by omega), if_neg (by omega)]

/-- The legal part of an `(i,j)`-fiber with `i < j` is an up-set in the smaller
coordinate: raising `cᵢ` at the expense of `cⱼ` preserves membership in
`E_{h,L}`.  (Consequently a fiber is never missing an interior state.) -/
theorem isMotzkin_fiber_mono {h L : ℕ} {i j : Fin L} (hij : (i : ℕ) < (j : ℕ))
    {c c' : Fin L → Fin 3} (hc : IsMotzkin h c)
    (hoff : ∀ k, k ≠ i → k ≠ j → c' k = c k)
    (hsum : (c' i : ℕ) + (c' j : ℕ) = (c i : ℕ) + (c j : ℕ))
    (hle : (c i : ℕ) ≤ (c' i : ℕ)) : IsMotzkin h c' := by
  have hcast : ((c' i : ℕ) : ℤ) + ((c' j : ℕ) : ℤ)
      = ((c i : ℕ) : ℤ) + ((c j : ℕ) : ℤ) := by exact_mod_cast hsum
  have hdnn : (0 : ℤ) ≤ ((c' i : ℕ) : ℤ) - ((c i : ℕ) : ℤ) := by
    have : ((c i : ℕ) : ℤ) ≤ ((c' i : ℕ) : ℤ) := by exact_mod_cast hle
    linarith
  have hi' : ((c' i : ℕ) : ℤ) = ((c i : ℕ) : ℤ) + (((c' i : ℕ) : ℤ) - ((c i : ℕ) : ℤ)) := by
    ring
  have hj' : ((c' j : ℕ) : ℤ) = ((c j : ℕ) : ℤ) - (((c' i : ℕ) : ℤ) - ((c i : ℕ) : ℤ)) := by
    linarith
  have key := mPartial_fiber_shift (h := h) hij hoff hi' hj'
  refine ⟨fun k hk => ?_, ?_⟩
  · have h1 : 0 ≤ mPartial h c k := hc.1 k hk
    rw [key k]
    split <;> omega
  · have hjL := j.isLt
    rw [key L, if_neg (by omega), hc.2, add_zero]

/-- The weight factors into the background weight of the frozen coordinates and
the two factors at `i` and `j`; the background factor is constant along the
`(i,j)`-fiber. -/
theorem mWeight_factor {L : ℕ} (c : Fin L → Fin 3) {i j : Fin L} (hij : i ≠ j) :
    mWeight c = (∏ k ∈ (univ.erase i).erase j, Nat.choose 2 (c k : ℕ))
      * Nat.choose 2 (c i : ℕ) * Nat.choose 2 (c j : ℕ) := by
  have h1 : (∏ k ∈ univ.erase i, Nat.choose 2 (c k : ℕ)) * Nat.choose 2 (c i : ℕ)
      = mWeight c := Finset.prod_erase_mul _ _ (mem_univ i)
  have hj : j ∈ univ.erase i := by simp [Ne.symm hij]
  have h2 : (∏ k ∈ (univ.erase i).erase j, Nat.choose 2 (c k : ℕ)) * Nat.choose 2 (c j : ℕ)
      = ∏ k ∈ univ.erase i, Nat.choose 2 (c k : ℕ) := Finset.prod_erase_mul _ _ hj
  rw [← h1, ← h2]; ring

/-! ## Nonnegativity of the two forms -/

theorem nativeForm_nonneg (h L : ℕ) (f : MotzkinState h L → ℝ) : 0 ≤ nativeForm h L f := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => ?_)
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => nativeTerm_nonneg f x i j

theorem heatBathForm_nonneg (h L : ℕ) (f : MotzkinState h L → ℝ) :
    0 ≤ heatBathForm h L f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => heatBathPair_nonneg i j f

/-! ## Local (single-state) contributions to a coordinate pair -/

/-- The heat-bath contribution of the single state `x` to the pair `(i,j)`. -/
noncomputable def hbLocal {h L : ℕ} (i j : Fin L) (f : MotzkinState h L → ℝ)
    (x : MotzkinState h L) : ℝ :=
  ∑ y ∈ fiber i j x, w x * w y / fiberWeight i j x * (f x - f y) ^ 2

/-- The native contribution of the single state `x` to the pair `(i,j)`. -/
noncomputable def natLocal {h L : ℕ} (i j : Fin L) (f : MotzkinState h L → ℝ)
    (x : MotzkinState h L) : ℝ :=
  nativeTerm f x i j + nativeTerm f x j i

theorem heatBathPair_eq_sum {h L : ℕ} (i j : Fin L) (f : MotzkinState h L → ℝ) :
    heatBathPair i j f = (1 / 2) * ∑ x : MotzkinState h L, hbLocal i j f x := rfl

theorem nativePair_eq_sum {h L : ℕ} (i j : Fin L) (f : MotzkinState h L → ℝ) :
    nativePair i j f = (1 / 2) * ∑ x : MotzkinState h L, natLocal i j f x := rfl

theorem natLocal_nonneg {h L : ℕ} (i j : Fin L) (f : MotzkinState h L → ℝ)
    (x : MotzkinState h L) : 0 ≤ natLocal i j f x :=
  add_nonneg (nativeTerm_nonneg f x i j) (nativeTerm_nonneg f x j i)

/-- A state on the `(i,j)`-fiber of `x` is determined by its value at `i`. -/
theorem eq_of_sameFiber_of_val_i {h L : ℕ} {i j : Fin L} {x y z : MotzkinState h L}
    (hy : SameFiber i j x y) (hz : SameFiber i j x z)
    (hval : (y.val i : ℕ) = (z.val i : ℕ)) : y = z := by
  refine MotzkinState.ext (funext fun k => ?_)
  by_cases hki : k = i
  · subst hki; exact Fin.ext hval
  · by_cases hkj : k = j
    · subst hkj
      have h1 := hy.2
      have h2 := hz.2
      exact Fin.ext (by omega)
    · rw [hy.1 k hki hkj, hz.1 k hki hkj]

/-- Raising the earlier coordinate at the expense of the later one is always a legal
move (this is `isMotzkin_fiber_mono` in the form used below). -/
theorem moveLegal_up {h L : ℕ} {i j : Fin L} (hij : (i : ℕ) < (j : ℕ))
    {x : MotzkinState h L} (hi : (x.val i : ℕ) ≤ 1) (hj : 1 ≤ (x.val j : ℕ)) :
    MoveLegal h x.val j i := by
  have hne : (j : Fin L) ≠ i := by
    intro hh; rw [hh] at hij; omega
  have hx : IsMotzkin h x.val := x.2
  refine ⟨hne, isMotzkin_fiber_mono hij hx (fun k hki hkj => moveFun_ne x.val hkj hki) ?_ ?_⟩
  · rw [moveFun_other x.val hne, moveFun_self]
    simp only [fsucc_val, fpred_val]
    omega
  · rw [moveFun_other x.val hne]
    simp only [fsucc_val]
    omega


/-! ## Weights along a fiber -/

/-- The weight of the coordinates frozen along the `(i,j)`-fiber. -/
noncomputable def bgWeight {h L : ℕ} (i j : Fin L) (x : MotzkinState h L) : ℝ :=
  ((∏ k ∈ (univ.erase i).erase j, Nat.choose 2 (x.val k : ℕ) : ℕ) : ℝ)

theorem bgWeight_pos {h L : ℕ} (i j : Fin L) (x : MotzkinState h L) : 0 < bgWeight i j x := by
  have hp : 0 < ∏ k ∈ (univ.erase i).erase j, Nat.choose 2 (x.val k : ℕ) :=
    Finset.prod_pos fun k _ => Nat.choose_pos (Fin.is_le _)
  simpa [bgWeight] using (Nat.cast_pos (α := ℝ)).2 hp

theorem w_eq_bg {h L : ℕ} {i j : Fin L} (hij : i ≠ j) (x : MotzkinState h L) :
    w x = bgWeight i j x * (Nat.choose 2 (x.val i : ℕ) : ℝ)
      * (Nat.choose 2 (x.val j : ℕ) : ℝ) := by
  have hfac := mWeight_factor x.val hij
  simp only [w, bgWeight]
  rw [hfac]
  push_cast
  ring

theorem bgWeight_congr {h L : ℕ} {i j : Fin L} {x y : MotzkinState h L}
    (hxy : SameFiber i j x y) : bgWeight i j y = bgWeight i j x := by
  simp only [bgWeight]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  rw [hxy.1 k hki hkj]

/-- The weight of a state on the `(i,j)`-fiber of `x`, in terms of the common
background weight and the two occupancies at `i` and `j`. -/
theorem w_of_fiber {h L : ℕ} {i j : Fin L} (hij : i ≠ j) {x y : MotzkinState h L}
    (hxy : SameFiber i j x y) :
    w y = bgWeight i j x * (Nat.choose 2 (y.val i : ℕ) : ℝ)
      * (Nat.choose 2 (y.val j : ℕ) : ℝ) := by
  rw [w_eq_bg hij y, bgWeight_congr hxy]

/-! ## Evaluating the native terms on a fiber -/

theorem mRate_zero_of_left {L : ℕ} (c : Fin L → Fin 3) (i j : Fin L) (hc : (c i : ℕ) = 0) :
    mRate c i j = 0 := by simp [mRate, hc]

theorem mRate_zero_of_right {L : ℕ} (c : Fin L → Fin 3) (i j : Fin L) (hc : (c j : ℕ) = 2) :
    mRate c i j = 0 := by simp [mRate, hc]

theorem nativeTerm_of_rate_zero {h L : ℕ} (f : MotzkinState h L → ℝ) (x : MotzkinState h L)
    (i j : Fin L) (hr : mRate x.val i j = 0) : nativeTerm f x i j = 0 := by
  unfold nativeTerm
  split
  · rw [hr]; ring
  · rfl

/-- If `y` is the state of the `(i,j)`-fiber of `x` one unit lower at `i`, then the
move `i → j` from `x` produces exactly `y`. -/
theorem moveFun_down_eq {h L : ℕ} {i j : Fin L} (hij : i ≠ j) {x y : MotzkinState h L}
    (hxy : SameFiber i j x y) (hi : 1 ≤ (x.val i : ℕ)) (hj : (x.val j : ℕ) ≤ 1)
    (hyi : (y.val i : ℕ) + 1 = (x.val i : ℕ)) : moveFun x.val i j = y.val := by
  have hsum := hxy.2
  funext k
  by_cases hki : k = i
  · subst hki
    rw [moveFun_self]
    exact Fin.ext (by simp only [fpred_val]; omega)
  · by_cases hkj : k = j
    · subst hkj
      rw [moveFun_other x.val hij]
      exact Fin.ext (by simp only [fsucc_val]; omega)
    · rw [moveFun_ne x.val hki hkj, hxy.1 k hki hkj]

/-- If `y` is the state of the `(i,j)`-fiber of `x` one unit higher at `i`, then the
move `j → i` from `x` produces exactly `y`. -/
theorem moveFun_up_eq {h L : ℕ} {i j : Fin L} (hij : i ≠ j) {x y : MotzkinState h L}
    (hxy : SameFiber i j x y) (hi : (x.val i : ℕ) ≤ 1) (hj : 1 ≤ (x.val j : ℕ))
    (hyi : (y.val i : ℕ) = (x.val i : ℕ) + 1) : moveFun x.val j i = y.val := by
  have hsum := hxy.2
  funext k
  by_cases hkj : k = j
  · subst hkj
    rw [moveFun_self]
    exact Fin.ext (by simp only [fpred_val]; omega)
  · by_cases hki : k = i
    · subst hki
      rw [moveFun_other x.val (Ne.symm hij)]
      exact Fin.ext (by simp only [fsucc_val]; omega)
    · rw [moveFun_ne x.val hkj hki, hxy.1 k hki hkj]

theorem nativeTerm_down {h L : ℕ} {i j : Fin L} (hij : i ≠ j) (f : MotzkinState h L → ℝ)
    {x y : MotzkinState h L} (hxy : SameFiber i j x y) (hi : 1 ≤ (x.val i : ℕ))
    (hj : (x.val j : ℕ) ≤ 1) (hyi : (y.val i : ℕ) + 1 = (x.val i : ℕ)) :
    nativeTerm f x i j = w x * mRate x.val i j * (f x - f y) ^ 2 := by
  have hfun := moveFun_down_eq hij hxy hi hj hyi
  have hM : IsMotzkin h (moveFun x.val i j) := by rw [hfun]; exact y.2
  have hleg : MoveLegal h x.val i j := ⟨hij, hM⟩
  have hstate : (⟨moveFun x.val i j, hleg.2⟩ : MotzkinState h L) = y := MotzkinState.ext hfun
  unfold nativeTerm
  rw [dif_pos hleg, hstate]

theorem nativeTerm_up {h L : ℕ} {i j : Fin L} (hij : i ≠ j) (f : MotzkinState h L → ℝ)
    {x y : MotzkinState h L} (hxy : SameFiber i j x y) (hi : (x.val i : ℕ) ≤ 1)
    (hj : 1 ≤ (x.val j : ℕ)) (hyi : (y.val i : ℕ) = (x.val i : ℕ) + 1) :
    nativeTerm f x j i = w x * mRate x.val j i * (f x - f y) ^ 2 := by
  have hfun := moveFun_up_eq hij hxy hi hj hyi
  have hM : IsMotzkin h (moveFun x.val j i) := by rw [hfun]; exact y.2
  have hleg : MoveLegal h x.val j i := ⟨Ne.symm hij, hM⟩
  have hstate : (⟨moveFun x.val j i, hleg.2⟩ : MotzkinState h L) = y := MotzkinState.ext hfun
  unfold nativeTerm
  rw [dif_pos hleg, hstate]

theorem sameFiber_moveDown {h L : ℕ} {i j : Fin L} (hij : i ≠ j) {x y : MotzkinState h L}
    (hi : 1 ≤ (x.val i : ℕ)) (hj : (x.val j : ℕ) ≤ 1)
    (hy : y.val = moveFun x.val i j) : SameFiber i j x y := by
  refine ⟨fun k hki hkj => by rw [hy, moveFun_ne x.val hki hkj], ?_⟩
  rw [hy, moveFun_self, moveFun_other x.val hij]
  simp only [fpred_val, fsucc_val]
  omega

theorem val_i_moveDown {h L : ℕ} {i j : Fin L} {x y : MotzkinState h L}
    (hy : y.val = moveFun x.val i j) : (y.val i : ℕ) = (x.val i : ℕ) - 1 := by
  rw [hy, moveFun_self, fpred_val]

theorem sameFiber_moveUp {h L : ℕ} {i j : Fin L} (hij : i ≠ j) {x y : MotzkinState h L}
    (hi : (x.val i : ℕ) ≤ 1) (hj : 1 ≤ (x.val j : ℕ))
    (hy : y.val = moveFun x.val j i) : SameFiber i j x y := by
  refine ⟨fun k hki hkj => by rw [hy, moveFun_ne x.val hkj hki], ?_⟩
  rw [hy, moveFun_other x.val (Ne.symm hij), moveFun_self]
  simp only [fpred_val, fsucc_val]
  omega

theorem val_i_moveUp {h L : ℕ} {i j : Fin L} (hij : i ≠ j) {x y : MotzkinState h L}
    (hi : (x.val i : ℕ) ≤ 1) (hy : y.val = moveFun x.val j i) :
    (y.val i : ℕ) = (x.val i : ℕ) + 1 := by
  rw [hy, moveFun_other x.val (Ne.symm hij), fsucc_val]
  omega

/-- If the `(i,j)`-fiber of `x` has no state one unit lower at `i`, the `i → j`
native term at `x` vanishes. -/
theorem nativeTerm_down_of_no_target {h L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (f : MotzkinState h L → ℝ) {x : MotzkinState h L}
    (hno : ∀ y ∈ fiber i j x, (y.val i : ℕ) + 1 ≠ (x.val i : ℕ)) :
    nativeTerm f x i j = 0 := by
  by_cases hi : 1 ≤ (x.val i : ℕ)
  · by_cases hj : (x.val j : ℕ) ≤ 1
    · unfold nativeTerm
      split
      · rename_i hleg
        obtain ⟨-, hM⟩ := hleg
        exfalso
        have hy : (⟨moveFun x.val i j, hM⟩ : MotzkinState h L).val = moveFun x.val i j := rfl
        refine hno ⟨moveFun x.val i j, hM⟩
          (mem_fiber_iff.mpr (sameFiber_moveDown hij hi hj hy)) ?_
        rw [val_i_moveDown hy]
        omega
      · rfl
    · exact nativeTerm_of_rate_zero f x i j
        (mRate_zero_of_right _ _ _ (by have := Fin.is_le (x.val j); omega))
  · exact nativeTerm_of_rate_zero f x i j (mRate_zero_of_left _ _ _ (by omega))

/-- If the `(i,j)`-fiber of `x` has no state one unit higher at `i`, the `j → i`
native term at `x` vanishes. -/
theorem nativeTerm_up_of_no_target {h L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (f : MotzkinState h L → ℝ) {x : MotzkinState h L}
    (hno : ∀ y ∈ fiber i j x, (y.val i : ℕ) ≠ (x.val i : ℕ) + 1) :
    nativeTerm f x j i = 0 := by
  by_cases hj : 1 ≤ (x.val j : ℕ)
  · by_cases hi : (x.val i : ℕ) ≤ 1
    · unfold nativeTerm
      split
      · rename_i hleg
        obtain ⟨-, hM⟩ := hleg
        exfalso
        have hy : (⟨moveFun x.val j i, hM⟩ : MotzkinState h L).val = moveFun x.val j i := rfl
        exact hno ⟨moveFun x.val j i, hM⟩
          (mem_fiber_iff.mpr (sameFiber_moveUp hij hi hj hy)) (val_i_moveUp hij hi hy)
      · rfl
    · exact nativeTerm_of_rate_zero f x j i
        (mRate_zero_of_right _ _ _ (by have := Fin.is_le (x.val i); omega))
  · exact nativeTerm_of_rate_zero f x j i (mRate_zero_of_left _ _ _ (by omega))

/-! ## Evaluating the heat-bath sum on a fiber -/

theorem fiber_self_eq {h L : ℕ} {i j : Fin L} {r x : MotzkinState h L}
    (hx : x ∈ fiber i j r) : fiber i j x = fiber i j r :=
  (fiber_eq_of_sameFiber (mem_fiber_iff.mp hx)).symm

theorem fiberWeight_eq_sum {h L : ℕ} {i j : Fin L} {r x : MotzkinState h L}
    (hx : x ∈ fiber i j r) : fiberWeight i j x = ∑ z ∈ fiber i j r, w z := by
  unfold fiberWeight; rw [fiber_self_eq hx]

theorem hbLocal_eq_sum {h L : ℕ} {i j : Fin L} (f : MotzkinState h L → ℝ)
    {r x : MotzkinState h L} (hx : x ∈ fiber i j r) :
    hbLocal i j f x
      = ∑ y ∈ fiber i j r, w x * w y / (∑ z ∈ fiber i j r, w z) * (f x - f y) ^ 2 := by
  unfold hbLocal; rw [fiber_self_eq hx, fiberWeight_eq_sum hx]

/-- A one-state fiber carries no heat-bath energy, so the comparison is trivial. -/
theorem fiber_le_singleton {h L : ℕ} {i j : Fin L} (f : MotzkinState h L → ℝ)
    {r x : MotzkinState h L} (hF : fiber i j r = {x}) :
    4 * ∑ z ∈ fiber i j r, hbLocal i j f z ≤ ∑ z ∈ fiber i j r, natLocal i j f z := by
  have hx : x ∈ fiber i j r := by rw [hF]; exact Finset.mem_singleton_self x
  have hzero : ∑ z ∈ fiber i j r, hbLocal i j f z = 0 := by
    rw [hF, Finset.sum_singleton, hbLocal_eq_sum f hx, hF]
    simp
  rw [hzero]
  simpa using Finset.sum_nonneg fun z (_ : z ∈ fiber i j r) => natLocal_nonneg i j f z

theorem hb_sum_pair {h L : ℕ} {i j : Fin L} (f : MotzkinState h L → ℝ)
    {r x y : MotzkinState h L} (hxy : x ≠ y) (hF : fiber i j r = {x, y}) :
    ∑ z ∈ fiber i j r, hbLocal i j f z
      = 2 * (w x * w y / (w x + w y)) * (f x - f y) ^ 2 := by
  have hx : x ∈ fiber i j r := by rw [hF]; simp
  have hy : y ∈ fiber i j r := by rw [hF]; simp
  rw [hF, Finset.sum_pair hxy, hbLocal_eq_sum f hx, hbLocal_eq_sum f hy, hF]
  simp only [Finset.sum_pair hxy]
  ring

theorem hb_sum_triple {h L : ℕ} {i j : Fin L} (f : MotzkinState h L → ℝ)
    {r x0 x1 x2 : MotzkinState h L} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (hF : fiber i j r = {x0, x1, x2}) :
    ∑ z ∈ fiber i j r, hbLocal i j f z
      = 2 * (w x0 * w x1 / (w x0 + w x1 + w x2)) * (f x0 - f x1) ^ 2
        + 2 * (w x0 * w x2 / (w x0 + w x1 + w x2)) * (f x0 - f x2) ^ 2
        + 2 * (w x1 * w x2 / (w x0 + w x1 + w x2)) * (f x1 - f x2) ^ 2 := by
  have hx0 : x0 ∈ fiber i j r := by rw [hF]; simp
  have hx1 : x1 ∈ fiber i j r := by rw [hF]; simp
  have hx2 : x2 ∈ fiber i j r := by rw [hF]; simp
  have hsum : ∀ g : MotzkinState h L → ℝ,
      ∑ z ∈ ({x0, x1, x2} : Finset (MotzkinState h L)), g z = g x0 + g x1 + g x2 := by
    intro g
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    ring
  rw [hF, hsum, hbLocal_eq_sum f hx0, hbLocal_eq_sum f hx1, hbLocal_eq_sum f hx2, hF]
  simp only [hsum]
  ring

/-- Two-state fibers: the two states are adjacent (they differ by one unit at `i`),
the single edge between them has native conductance `4W`, and the heat-bath
conductance `w x w y / (w x + w y)` is at most `W`. -/
theorem fiber_le_pair {h L : ℕ} {i j : Fin L} (hij : (i : ℕ) < (j : ℕ))
    (f : MotzkinState h L → ℝ) {r x y : MotzkinState h L} (hxy : x ≠ y)
    (hF : fiber i j r = {x, y}) (hval : (y.val i : ℕ) = (x.val i : ℕ) + 1) :
    4 * ∑ z ∈ fiber i j r, hbLocal i j f z ≤ ∑ z ∈ fiber i j r, natLocal i j f z := by
  have hne : i ≠ j := fun hh => by rw [hh] at hij; omega
  have hx : x ∈ fiber i j r := by rw [hF]; simp
  have hy : y ∈ fiber i j r := by rw [hF]; simp
  have hfx : SameFiber i j x y :=
    sameFiber_trans (sameFiber_symm (mem_fiber_iff.mp hx)) (mem_fiber_iff.mp hy)
  have hsum := hfx.2
  have hxi2 := Fin.is_le (x.val i)
  have hxj2 := Fin.is_le (x.val j)
  have hyi2 := Fin.is_le (y.val i)
  have hyj2 := Fin.is_le (y.val j)
  have hp1 : (x.val i : ℕ) ≤ 1 := by omega
  have hb1 : 1 ≤ (x.val j : ℕ) := by omega
  have hyj : (y.val j : ℕ) = (x.val j : ℕ) - 1 := by omega
  -- the four native terms
  have hnx : nativeTerm f x i j = 0 := by
    refine nativeTerm_down_of_no_target hne f (fun z hz => ?_)
    rw [fiber_self_eq hx, hF] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · omega
    · rw [Finset.mem_singleton] at hz'; subst hz'; omega
  have hny : nativeTerm f y j i = 0 := by
    refine nativeTerm_up_of_no_target hne f (fun z hz => ?_)
    rw [fiber_self_eq hy, hF] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · omega
    · rw [Finset.mem_singleton] at hz'; subst hz'; omega
  have hux : nativeTerm f x j i = w x * mRate x.val j i * (f x - f y) ^ 2 :=
    nativeTerm_up hne f hfx hp1 hb1 hval
  have hdy : nativeTerm f y i j = w y * mRate y.val i j * (f y - f x) ^ 2 :=
    nativeTerm_down hne f (sameFiber_symm hfx) (by omega) (by omega) (by omega)
  have hnat : ∑ z ∈ fiber i j r, natLocal i j f z
      = (w x * mRate x.val j i + w y * mRate y.val i j) * (f x - f y) ^ 2 := by
    rw [hF, Finset.sum_pair hxy]
    unfold natLocal
    rw [hnx, hny, hux, hdy]
    ring
  -- the weights
  have hW : 0 < bgWeight i j x := bgWeight_pos i j x
  have hwx := w_eq_bg hne x
  have hwy := w_of_fiber hne hfx
  have hrx : mRate x.val j i = ((x.val j : ℕ) : ℝ) * (2 - ((x.val i : ℕ) : ℝ)) := rfl
  have hry : mRate y.val i j = ((y.val i : ℕ) : ℝ) * (2 - ((y.val j : ℕ) : ℝ)) := rfl
  rw [hval, hyj] at hwy hry
  have hcase : ((x.val i : ℕ) = 0 ∧ (x.val j : ℕ) = 1) ∨ ((x.val i : ℕ) = 0 ∧ (x.val j : ℕ) = 2)
      ∨ ((x.val i : ℕ) = 1 ∧ (x.val j : ℕ) = 1) ∨ ((x.val i : ℕ) = 1 ∧ (x.val j : ℕ) = 2) := by
    omega
  have hN : w x * mRate x.val j i + w y * mRate y.val i j = 8 * bgWeight i j x := by
    rcases hcase with ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ <;>
      rw [hwx, hwy, hrx, hry, hp, hb] <;> norm_num [Nat.choose] <;> ring
  have hD : w x * w y / (w x + w y) ≤ bgWeight i j x := by
    have hxpos : 0 < w x := w_pos x
    have hypos : 0 < w y := w_pos y
    rw [div_le_iff₀ (by linarith)]
    rcases hcase with ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ <;>
      rw [hwx, hwy, hp, hb] <;> norm_num [Nat.choose] <;> nlinarith [hW]
  rw [hb_sum_pair f hxy hF, hnat, hN]
  have ht : (0 : ℝ) ≤ (f x - f y) ^ 2 := sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hD ht]

/-- Three-state fibers: necessarily the fiber `(0,2), (1,1), (2,0)` with weights
`(W, 4W, W)`; the comparison is `heatBath_three`. -/
theorem fiber_le_triple {h L : ℕ} {i j : Fin L} (hij : (i : ℕ) < (j : ℕ))
    (f : MotzkinState h L → ℝ) {r x0 x1 x2 : MotzkinState h L}
    (hF : fiber i j r = {x0, x1, x2}) (h0 : (x0.val i : ℕ) = 0)
    (h1 : (x1.val i : ℕ) = 1) (h2 : (x2.val i : ℕ) = 2) :
    4 * ∑ z ∈ fiber i j r, hbLocal i j f z ≤ ∑ z ∈ fiber i j r, natLocal i j f z := by
  have hne : i ≠ j := fun hh => by rw [hh] at hij; omega
  have hm0 : x0 ∈ fiber i j r := by rw [hF]; simp
  have hm1 : x1 ∈ fiber i j r := by rw [hF]; simp
  have hm2 : x2 ∈ fiber i j r := by rw [hF]; simp
  have hf01 : SameFiber i j x0 x1 :=
    sameFiber_trans (sameFiber_symm (mem_fiber_iff.mp hm0)) (mem_fiber_iff.mp hm1)
  have hf02 : SameFiber i j x0 x2 :=
    sameFiber_trans (sameFiber_symm (mem_fiber_iff.mp hm0)) (mem_fiber_iff.mp hm2)
  have hf12 : SameFiber i j x1 x2 :=
    sameFiber_trans (sameFiber_symm (mem_fiber_iff.mp hm1)) (mem_fiber_iff.mp hm2)
  have e01 := hf01.2
  have e02 := hf02.2
  have hb0' := Fin.is_le (x0.val j)
  have hb2' : (0 : ℕ) ≤ (x2.val j : ℕ) := Nat.zero_le _
  have hb0 : (x0.val j : ℕ) = 2 := by omega
  have hb1 : (x1.val j : ℕ) = 1 := by omega
  have hb2 : (x2.val j : ℕ) = 0 := by omega
  have d01 : x0 ≠ x1 := fun hh => by rw [hh] at h0; omega
  have d02 : x0 ≠ x2 := fun hh => by rw [hh] at h0; omega
  have d12 : x1 ≠ x2 := fun hh => by rw [hh] at h1; omega
  -- rates
  have hr0 : mRate x0.val j i = 4 := by unfold mRate; rw [h0, hb0]; norm_num
  have hr1d : mRate x1.val i j = 1 := by unfold mRate; rw [h1, hb1]; norm_num
  have hr1u : mRate x1.val j i = 1 := by unfold mRate; rw [h1, hb1]; norm_num
  have hr2 : mRate x2.val i j = 4 := by unfold mRate; rw [h2, hb2]; norm_num
  -- native terms
  have t0d : nativeTerm f x0 i j = 0 :=
    nativeTerm_of_rate_zero f x0 i j (mRate_zero_of_left _ _ _ h0)
  have t2u : nativeTerm f x2 j i = 0 :=
    nativeTerm_of_rate_zero f x2 j i (mRate_zero_of_left _ _ _ hb2)
  have t0u : nativeTerm f x0 j i = w x0 * mRate x0.val j i * (f x0 - f x1) ^ 2 :=
    nativeTerm_up hne f hf01 (by omega) (by omega) (by omega)
  have t1d : nativeTerm f x1 i j = w x1 * mRate x1.val i j * (f x1 - f x0) ^ 2 :=
    nativeTerm_down hne f (sameFiber_symm hf01) (by omega) (by omega) (by omega)
  have t1u : nativeTerm f x1 j i = w x1 * mRate x1.val j i * (f x1 - f x2) ^ 2 :=
    nativeTerm_up hne f hf12 (by omega) (by omega) (by omega)
  have t2d : nativeTerm f x2 i j = w x2 * mRate x2.val i j * (f x2 - f x1) ^ 2 :=
    nativeTerm_down hne f (sameFiber_symm hf12) (by omega) (by omega) (by omega)
  -- weights
  have hW : 0 < bgWeight i j x0 := bgWeight_pos i j x0
  have hw0 : w x0 = bgWeight i j x0 := by
    rw [w_eq_bg hne x0, h0, hb0]; norm_num [Nat.choose]
  have hw1 : w x1 = 4 * bgWeight i j x0 := by
    rw [w_of_fiber hne hf01, h1, hb1]; norm_num [Nat.choose]; ring
  have hw2 : w x2 = bgWeight i j x0 := by
    rw [w_of_fiber hne hf02, h2, hb2]; norm_num [Nat.choose]
  have hsum3 : ∀ g : MotzkinState h L → ℝ,
      ∑ z ∈ ({x0, x1, x2} : Finset (MotzkinState h L)), g z = g x0 + g x1 + g x2 := by
    intro g
    rw [Finset.sum_insert (by simp [d01, d02]), Finset.sum_pair d12]
    ring
  have hnat : ∑ z ∈ fiber i j r, natLocal i j f z
      = 8 * bgWeight i j x0 * (f x0 - f x1) ^ 2
        + 8 * bgWeight i j x0 * (f x1 - f x2) ^ 2 := by
    rw [hF, hsum3]
    unfold natLocal
    rw [t0d, t0u, t1d, t1u, t2d, t2u, hr0, hr1d, hr1u, hr2, hw0, hw1, hw2]
    ring
  rw [hb_sum_triple f d01 d02 d12 hF, hnat, hw0, hw1, hw2,
    show bgWeight i j x0 + 4 * bgWeight i j x0 + bgWeight i j x0 = 6 * bgWeight i j x0 from by
      ring]
  linarith [heatBath_three (bgWeight i j x0) (f x0) (f x1) (f x2) hW]

/-! ## Classification of the fibers -/

theorem fiber_eq_of_val {h L : ℕ} {i j : Fin L} {r y z : MotzkinState h L}
    (hy : y ∈ fiber i j r) (hz : z ∈ fiber i j r) (hval : (y.val i : ℕ) = (z.val i : ℕ)) :
    y = z :=
  eq_of_sameFiber_of_val_i (mem_fiber_iff.mp hy) (mem_fiber_iff.mp hz) hval

theorem val_i_cases {h L : ℕ} {i : Fin L} (z : MotzkinState h L) :
    (z.val i : ℕ) = 0 ∨ (z.val i : ℕ) = 1 ∨ (z.val i : ℕ) = 2 := by
  have := Fin.is_le (z.val i); omega

/-- The up-set property: a fiber containing both `(0,2)` and `(2,0)` contains the
middle state `(1,1)`.  This is the case on which the comparison would fail, and it
is excluded by `isMotzkin_fiber_mono` (through `moveLegal_up`). -/
theorem exists_middle {h L : ℕ} {i j : Fin L} (hij : (i : ℕ) < (j : ℕ))
    {r x0 x2 : MotzkinState h L} (hm0 : x0 ∈ fiber i j r) (hm2 : x2 ∈ fiber i j r)
    (h0 : (x0.val i : ℕ) = 0) (h2 : (x2.val i : ℕ) = 2) :
    ∃ z ∈ fiber i j r, (z.val i : ℕ) = 1 := by
  have hne : i ≠ j := fun hh => by rw [hh] at hij; omega
  have hf02 : SameFiber i j x0 x2 :=
    sameFiber_trans (sameFiber_symm (mem_fiber_iff.mp hm0)) (mem_fiber_iff.mp hm2)
  have e02 := hf02.2
  have hb0' := Fin.is_le (x0.val j)
  have hb0 : (x0.val j : ℕ) = 2 := by omega
  obtain ⟨-, hM⟩ :=
    moveLegal_up hij (x := x0) (by omega) (by omega)
  have hy : (⟨moveFun x0.val j i, hM⟩ : MotzkinState h L).val = moveFun x0.val j i := rfl
  refine ⟨⟨moveFun x0.val j i, hM⟩, ?_, ?_⟩
  · exact mem_fiber_iff.mpr (sameFiber_trans (mem_fiber_iff.mp hm0)
      (sameFiber_moveUp hne (by omega) (by omega) hy))
  · rw [val_i_moveUp hne (by omega) hy, h0]

/-- The per-fiber form of Lemma `lem:heatbath`: on every `(i,j)`-fiber, four times the
heat-bath energy is at most the native energy. -/
theorem fiber_le {h L : ℕ} {i j : Fin L} (hij : (i : ℕ) < (j : ℕ))
    (f : MotzkinState h L → ℝ) (r : MotzkinState h L) :
    4 * ∑ z ∈ fiber i j r, hbLocal i j f z ≤ ∑ z ∈ fiber i j r, natLocal i j f z := by
  classical
  by_cases c0 : ∃ z ∈ fiber i j r, (z.val i : ℕ) = 0
  · obtain ⟨x0, hm0, h0⟩ := c0
    by_cases c1 : ∃ z ∈ fiber i j r, (z.val i : ℕ) = 1
    · obtain ⟨x1, hm1, h1⟩ := c1
      by_cases c2 : ∃ z ∈ fiber i j r, (z.val i : ℕ) = 2
      · obtain ⟨x2, hm2, h2⟩ := c2
        refine fiber_le_triple hij f ?_ h0 h1 h2
        refine Finset.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
        · rcases val_i_cases (i := i) z with hv | hv | hv
          · simp [fiber_eq_of_val hz hm0 (by omega)]
          · simp [fiber_eq_of_val hz hm1 (by omega)]
          · simp [fiber_eq_of_val hz hm2 (by omega)]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
      · refine fiber_le_pair hij f (x := x0) (y := x1) (fun hh => by rw [hh] at h0; omega) ?_
          (by omega)
        refine Finset.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
        · rcases val_i_cases (i := i) z with hv | hv | hv
          · simp [fiber_eq_of_val hz hm0 (by omega)]
          · simp [fiber_eq_of_val hz hm1 (by omega)]
          · exact absurd ⟨z, hz, hv⟩ c2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
    · by_cases c2 : ∃ z ∈ fiber i j r, (z.val i : ℕ) = 2
      · obtain ⟨x2, hm2, h2⟩ := c2
        exact absurd (exists_middle hij hm0 hm2 h0 h2) c1
      · refine fiber_le_singleton f (x := x0) ?_
        refine Finset.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
        · rcases val_i_cases (i := i) z with hv | hv | hv
          · simp [fiber_eq_of_val hz hm0 (by omega)]
          · exact absurd ⟨z, hz, hv⟩ c1
          · exact absurd ⟨z, hz, hv⟩ c2
        · rw [Finset.mem_singleton] at hz; subst hz; exact hm0
  · by_cases c1 : ∃ z ∈ fiber i j r, (z.val i : ℕ) = 1
    · obtain ⟨x1, hm1, h1⟩ := c1
      by_cases c2 : ∃ z ∈ fiber i j r, (z.val i : ℕ) = 2
      · obtain ⟨x2, hm2, h2⟩ := c2
        refine fiber_le_pair hij f (x := x1) (y := x2) (fun hh => by rw [hh] at h1; omega) ?_
          (by omega)
        refine Finset.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
        · rcases val_i_cases (i := i) z with hv | hv | hv
          · exact absurd ⟨z, hz, hv⟩ c0
          · simp [fiber_eq_of_val hz hm1 (by omega)]
          · simp [fiber_eq_of_val hz hm2 (by omega)]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
      · refine fiber_le_singleton f (x := x1) ?_
        refine Finset.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
        · rcases val_i_cases (i := i) z with hv | hv | hv
          · exact absurd ⟨z, hz, hv⟩ c0
          · simp [fiber_eq_of_val hz hm1 (by omega)]
          · exact absurd ⟨z, hz, hv⟩ c2
        · rw [Finset.mem_singleton] at hz; subst hz; exact hm1
    · by_cases c2 : ∃ z ∈ fiber i j r, (z.val i : ℕ) = 2
      · obtain ⟨x2, hm2, h2⟩ := c2
        refine fiber_le_singleton f (x := x2) ?_
        refine Finset.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
        · rcases val_i_cases (i := i) z with hv | hv | hv
          · exact absurd ⟨z, hz, hv⟩ c0
          · exact absurd ⟨z, hz, hv⟩ c1
          · simp [fiber_eq_of_val hz hm2 (by omega)]
        · rw [Finset.mem_singleton] at hz; subst hz; exact hm2
      · exfalso
        rcases val_i_cases (i := i) r with hv | hv | hv
        · exact c0 ⟨r, self_mem_fiber i j r, hv⟩
        · exact c1 ⟨r, self_mem_fiber i j r, hv⟩
        · exact c2 ⟨r, self_mem_fiber i j r, hv⟩

/-! ## Aggregation: Lemma `lem:heatbath` -/

/-- Summing the per-fiber comparison over the fibers of the pair `(i,j)`. -/
theorem sum_le_of_fiber {h L : ℕ} {i j : Fin L} (hij : (i : ℕ) < (j : ℕ))
    (f : MotzkinState h L → ℝ) :
    4 * ∑ x : MotzkinState h L, hbLocal i j f x
      ≤ ∑ x : MotzkinState h L, natLocal i j f x := by
  classical
  have hmaps : ∀ x ∈ (univ : Finset (MotzkinState h L)),
      fiber i j x ∈ univ.image (fun y : MotzkinState h L => fiber i j y) :=
    fun x _ => Finset.mem_image_of_mem _ (mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (hbLocal i j f),
      ← Finset.sum_fiberwise_of_maps_to hmaps (natLocal i j f), Finset.mul_sum]
  refine Finset.sum_le_sum (fun F hF => ?_)
  obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hF
  have hfilter : (univ.filter (fun x : MotzkinState h L => fiber i j x = F)) = fiber i j r := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hz
      have hzz : z ∈ fiber i j z := self_mem_fiber i j z
      rw [hz, ← hr] at hzz
      exact hzz
    · intro hz
      rw [← hr]
      exact (fiber_eq_of_sameFiber (mem_fiber_iff.mp hz)).symm
  rw [hfilter]
  exact fiber_le hij f r

/-- The pair form of Lemma `lem:heatbath`. -/
theorem nativePair_ge_heatBathPair {h L : ℕ} {i j : Fin L} (hij : (i : ℕ) < (j : ℕ))
    (f : MotzkinState h L → ℝ) : 4 * heatBathPair i j f ≤ nativePair i j f := by
  rw [heatBathPair_eq_sum, nativePair_eq_sum]
  linarith [sum_le_of_fiber hij f]

/-- **Lemma `lem:heatbath`.**  The native exchange form dominates four times the heat-bath
form. -/
theorem nativeForm_ge_heatBath (h L : ℕ) (f : MotzkinState h L → ℝ) :
    4 * heatBathForm h L f ≤ nativeForm h L f := by
  rw [nativeForm_eq_sum_pairs]
  unfold heatBathForm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hij : (i : ℕ) < (j : ℕ) := by
    have := (mem_filter.mp hj).2
    exact this
  exact nativePair_ge_heatBathPair hij f

end DyckCert
