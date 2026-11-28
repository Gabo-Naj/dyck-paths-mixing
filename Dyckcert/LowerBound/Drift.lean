/-
Helper lemmas for the targets `mountain_exists` and `drift`.

Everything is stated via `height` because `midHeight`/`expMidHeight` are
defined downstream in `Setup/Toolkit.lean`; that file derives the two targets
from `mountain_exists'` and `drift_height` below.
-/
import Dyckcert.Setup.Skeleton
import Dyckcert.Setup.Raising
namespace DyckCert

open Finset

/-- Card of `{i : Fin m | (i : ℕ) < k}` is `min k m`. -/
lemma card_filter_val_lt (m k : ℕ) :
    (univ.filter fun i : Fin m => (i : ℕ) < k).card = min k m := by
  rw [Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0) m,
    ← Finset.card_filter]
  have h : (Finset.range m).filter (fun j => j < k) = Finset.range (min k m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

/-- Splitting the positions `< k` by letter. -/
lemma card_filter_lt_split (m k : ℕ) (w : Fin m → Bool) :
    (univ.filter fun i : Fin m => (i : ℕ) < k ∧ w i = true).card
      + (univ.filter fun i : Fin m => (i : ℕ) < k ∧ w i = false).card
      = min k m := by
  rw [← card_filter_val_lt m k, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (i : ℕ) < k <;> cases hw : w i <;> simp [h]

/-- Splitting the positions carrying letter `b` by `< k` versus `≥ k`. -/
lemma card_filter_le_split (m k : ℕ) (b : Bool) (w : Fin m → Bool) :
    (univ.filter fun i : Fin m => (i : ℕ) < k ∧ w i = b).card
      + (univ.filter fun i : Fin m => k ≤ (i : ℕ) ∧ w i = b).card
      = (univ.filter fun i : Fin m => w i = b).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hw : w i = b
  · simp only [hw, and_true, if_true]
    split_ifs <;> omega
  · simp [hw]

/-- The letters partition the positions. -/
lemma card_filter_true_add_false (m : ℕ) (w : Fin m → Bool) :
    (univ.filter fun i : Fin m => w i = true).card
      + (univ.filter fun i : Fin m => w i = false).card = m := by
  have h := card_filter_lt_split m m w
  have ht : (univ.filter fun i : Fin m => (i : ℕ) < m ∧ w i = true)
      = univ.filter fun i : Fin m => w i = true := by
    ext i; simp
  have hf : (univ.filter fun i : Fin m => (i : ℕ) < m ∧ w i = false)
      = univ.filter fun i : Fin m => w i = false := by
    ext i; simp
  rw [ht, hf] at h
  omega

/-- A Dyck word has exactly `n` up-steps. -/
lemma card_true_of_isDyck {n : ℕ} (w : Fin (2 * n) → Bool) (hw : IsDyck n w) :
    (univ.filter fun i : Fin (2 * n) => w i = true).card = n := by
  have h0 := hw.2
  simp only [height] at h0
  have hT : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < 2 * n ∧ w i = true)
      = univ.filter fun i : Fin (2 * n) => w i = true := by
    ext i; simp
  have hF : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < 2 * n ∧ w i = false)
      = univ.filter fun i : Fin (2 * n) => w i = false := by
    ext i; simp
  rw [hT, hF] at h0
  have h1 := card_filter_true_add_false (2 * n) w
  omega

/-- Up-steps of the mountain word below `k`. -/
lemma card_mountain_true (n k : ℕ) :
    (univ.filter fun i : Fin (2 * n) =>
      (i : ℕ) < k ∧ (decide ((i : ℕ) < n)) = true).card = min k n := by
  have h : (univ.filter fun i : Fin (2 * n) =>
      (i : ℕ) < k ∧ (decide ((i : ℕ) < n)) = true)
      = univ.filter fun i : Fin (2 * n) => (i : ℕ) < min k n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    omega
  rw [h, card_filter_val_lt]
  omega

/-- The mountain `UⁿDⁿ` is a Dyck word. -/
lemma mountain_isDyck (n : ℕ) :
    IsDyck n (fun i : Fin (2 * n) => decide ((i : ℕ) < n)) := by
  constructor
  · intro k hk
    simp only [height]
    have h1 := card_mountain_true n k
    have h2 := card_filter_lt_split (2 * n) k
      (fun i : Fin (2 * n) => decide ((i : ℕ) < n))
    omega
  · simp only [height]
    have h1 := card_mountain_true n (2 * n)
    have h2 := card_filter_lt_split (2 * n) (2 * n)
      (fun i : Fin (2 * n) => decide ((i : ℕ) < n))
    omega

/-- The mountain has midpoint height `n` (`midHeight` is stated via `height`
here, since `midHeight` is defined downstream in `Setup/Toolkit.lean`). -/
theorem mountain_exists' (n : ℕ) (_hn : 1 ≤ n) :
    ∃ x₀ : DyckWordN n, height n x₀.1 n = n := by
  refine ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩, ?_⟩
  simp only [height]
  have h1 := card_mountain_true n n
  have h2 := card_filter_lt_split (2 * n) n
    (fun i : Fin (2 * n) => decide ((i : ℕ) < n))
  omega

/-- Regrouping a fiberwise-weighted sum over states as a sum over proposal
pairs. -/
lemma regroup (n : ℕ) (x : DyckWordN n) (g : DyckWordN n → ℝ) :
    ∑ y : DyckWordN n,
        (((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
            p.1 < p.2 ∧ step n x p.1 p.2 = y).card : ℝ) * g y) =
      ∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
        g (step n x p.1 p.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : Fin (2 * n) × Fin (2 * n) => step n x p.1 p.2)
      (t := univ) (fun p _ => Finset.mem_univ _)
      (fun p : Fin (2 * n) × Fin (2 * n) => g (step n x p.1 p.2))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2).filter
        (fun p => step n x p.1 p.2 = y)
      = univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          p.1 < p.2 ∧ step n x p.1 p.2 = y := by
    rw [Finset.filter_filter]
  rw [← h1, Finset.sum_congr rfl
    (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- The `P`-weighted average of `g` is the plain average over proposal pairs. -/
lemma sum_P_mul (n : ℕ) (x : DyckWordN n) (g : DyckWordN n → ℝ) :
    ∑ y : DyckWordN n, (P n x y : ℝ) * g y =
      (∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
        g (step n x p.1 p.2)) / (numPairs n : ℝ) := by
  simp only [P]
  push_cast
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div, regroup n x g]

/-- There are `n(2n−1)` proposal pairs. -/
lemma card_pairs (n : ℕ) :
    (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2).card
      = numPairs n := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ j : Fin (2 * n),
      (∑ i : Fin (2 * n), if i < j then 1 else 0) = (j : ℕ) := by
    intro j
    rw [← Finset.card_filter]
    have h : (univ.filter fun i : Fin (2 * n) => i < j)
        = univ.filter fun i : Fin (2 * n) => (i : ℕ) < (j : ℕ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [h, card_filter_val_lt]
    have := j.isLt
    omega
  rw [Finset.sum_congr rfl fun j _ => hinner j,
    Fin.sum_univ_eq_sum_range (fun j => j) (2 * n), Finset.sum_range_id]
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rfl

/-- Swapping two positions carrying the same letter fixes the word. -/
lemma swapWord_eq_of_eq {n : ℕ} (w : Fin (2 * n) → Bool) (i j : Fin (2 * n))
    (h : w i = w j) : swapWord n w i j = w := by
  funext m
  simp only [swapWord, Function.comp_apply]
  by_cases hmi : m = i
  · subst hmi; rw [Equiv.swap_apply_left]; exact h.symm
  · by_cases hmj : m = j
    · subst hmj; rw [Equiv.swap_apply_right]; exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hmi hmj]

/-- A proposed swap of equal letters is a no-op. -/
lemma step_eq_self_of_eq {n : ℕ} (x : DyckWordN n) (i j : Fin (2 * n))
    (h : x.1 i = x.1 j) : step n x i j = x := by
  simp only [step, swapWord_eq_of_eq x.1 i j h]
  rw [dif_pos x.2]
  exact Subtype.ext rfl

/-- A legal proposed swap moves to the swapped word. -/
lemma step_eq_of_legal {n : ℕ} (x : DyckWordN n) (i j : Fin (2 * n))
    (h : IsDyck n (swapWord n x.1 i j)) :
    step n x i j = ⟨swapWord n x.1 i j, h⟩ := by
  simp only [step]
  rw [dif_pos h]

/-- An illegal proposed swap is rejected. -/
lemma step_eq_of_illegal {n : ℕ} (x : DyckWordN n) (i j : Fin (2 * n))
    (h : ¬ IsDyck n (swapWord n x.1 i j)) : step n x i j = x := by
  simp only [step]
  rw [dif_neg h]

/-- Per-pair drift bound: for a proposal `i < j`, the
midpoint height changes by at least `2·𝟙[D-U crossing] − 2·𝟙[U-D crossing]`. -/
lemma height_step_ge (n : ℕ) (x : DyckWordN n) (i j : Fin (2 * n)) (hij : i < j) :
    height n x.1 n
      + 2 * (if x.1 i = false ∧ x.1 j = true ∧ (i : ℕ) < n ∧ n ≤ (j : ℕ)
          then (1 : ℤ) else 0)
      - 2 * (if x.1 i = true ∧ x.1 j = false ∧ (i : ℕ) < n ∧ n ≤ (j : ℕ)
          then (1 : ℤ) else 0)
      ≤ height n (step n x i j).1 n := by
  have hijn : (i : ℕ) < (j : ℕ) := hij
  cases hi : x.1 i <;> cases hj : x.1 j
  · -- D-D: no-op
    rw [step_eq_self_of_eq x i j (by rw [hi, hj])]
    simp
  · -- D-U: raising move, always legal, gain `2·𝟙[crossing]`
    have hd := isDyck_swap_of_lt x.1 x.2 i j hij hi hj
    have hh' : height n (step n x i j).1 n
        = height n x.1 n + 2 * ((if (i : ℕ) < n then (1 : ℤ) else 0)
            - (if (j : ℕ) < n then (1 : ℤ) else 0)) := by
      rw [step_eq_of_legal x i j hd]
      exact height_swapWord n x.1 i j (ne_of_lt hij) hi hj n
    rw [hh']
    simp only [true_and, reduceCtorEq, false_and, and_false, if_false,
      mul_zero, sub_zero]
    split_ifs <;> omega
  · -- U-D: possibly rejected; loss at most `2·𝟙[crossing]`
    by_cases hd : IsDyck n (swapWord n x.1 i j)
    · have hcomm : swapWord n x.1 i j = swapWord n x.1 j i := by
        simp only [swapWord]
        rw [Equiv.swap_comm]
      have hh' : height n (step n x i j).1 n
          = height n x.1 n + 2 * ((if (j : ℕ) < n then (1 : ℤ) else 0)
              - (if (i : ℕ) < n then (1 : ℤ) else 0)) := by
        rw [step_eq_of_legal x i j hd]
        change height n (swapWord n x.1 i j) n = _
        rw [hcomm]
        exact height_swapWord n x.1 j i (Ne.symm (ne_of_lt hij)) hj hi n
      rw [hh']
      simp only [true_and, reduceCtorEq, false_and, and_false, if_false,
        mul_zero]
      split_ifs <;> omega
    · rw [step_eq_of_illegal x i j hd]
      simp only [true_and, reduceCtorEq, false_and, and_false, if_false,
        mul_zero]
      split_ifs <;> omega
  · -- U-U: no-op
    rw [step_eq_self_of_eq x i j (by rw [hi, hj])]
    simp

/-- Pairs cut out by independent conditions on the two coordinates are
counted by a product. -/
lemma card_cross_product (n : ℕ) (q r : Fin (2 * n) → Prop)
    [DecidablePred q] [DecidablePred r] :
    (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => q p.1 ∧ r p.2).card
      = (univ.filter q).card * (univ.filter r).card := by
  rw [← Finset.univ_product_univ, Finset.filter_product, Finset.card_product]

/-- Summing the per-pair bound over all proposal pairs: the total midpoint
height after one proposal drops by at most `2(B − A)` below `N·H`, where `A`
and `B` count crossing D-U resp. U-D pairs. -/
lemma sum_height_step_ge (n : ℕ) (x : DyckWordN n) :
    ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2).card : ℤ)
        * height n x.1 n
      + 2 * ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          ((p.1 : ℕ) < n ∧ x.1 p.1 = false) ∧ (n ≤ (p.2 : ℕ) ∧ x.1 p.2 = true)).card : ℤ)
      - 2 * ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          ((p.1 : ℕ) < n ∧ x.1 p.1 = true) ∧ (n ≤ (p.2 : ℕ) ∧ x.1 p.2 = false)).card : ℤ)
      ≤ ∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
          height n (step n x p.1 p.2).1 n := by
  have hpt := Finset.sum_le_sum
    (s := univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2)
    (f := fun p : Fin (2 * n) × Fin (2 * n) =>
      height n x.1 n
        + 2 * (if x.1 p.1 = false ∧ x.1 p.2 = true ∧ (p.1 : ℕ) < n ∧ n ≤ (p.2 : ℕ)
            then (1 : ℤ) else 0)
        - 2 * (if x.1 p.1 = true ∧ x.1 p.2 = false ∧ (p.1 : ℕ) < n ∧ n ≤ (p.2 : ℕ)
            then (1 : ℤ) else 0))
    (g := fun p : Fin (2 * n) × Fin (2 * n) => height n (step n x p.1 p.2).1 n)
    (fun p hp => height_step_ge n x p.1 p.2 (Finset.mem_filter.mp hp).2)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole,
    nsmul_eq_mul] at hpt
  have hA : (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2).filter
        (fun p => x.1 p.1 = false ∧ x.1 p.2 = true ∧ (p.1 : ℕ) < n ∧ n ≤ (p.2 : ℕ))
      = univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          ((p.1 : ℕ) < n ∧ x.1 p.1 = false) ∧ (n ≤ (p.2 : ℕ) ∧ x.1 p.2 = true) := by
    rw [Finset.filter_filter]
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro ⟨-, h1, h2, h3, h4⟩
      exact ⟨⟨h3, h1⟩, h4, h2⟩
    · rintro ⟨⟨h3, h1⟩, h4, h2⟩
      exact ⟨by omega, h1, h2, h3, h4⟩
  have hB : (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2).filter
        (fun p => x.1 p.1 = true ∧ x.1 p.2 = false ∧ (p.1 : ℕ) < n ∧ n ≤ (p.2 : ℕ))
      = univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          ((p.1 : ℕ) < n ∧ x.1 p.1 = true) ∧ (n ≤ (p.2 : ℕ) ∧ x.1 p.2 = false) := by
    rw [Finset.filter_filter]
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro ⟨-, h1, h2, h3, h4⟩
      exact ⟨⟨h3, h1⟩, h4, h2⟩
    · rintro ⟨⟨h3, h1⟩, h4, h2⟩
      exact ⟨by omega, h1, h2, h3, h4⟩
  rw [hA, hB] at hpt
  exact hpt

/-- The drift inequality, stated via `height` (`midHeight`/`expMidHeight`
live downstream in `Setup/Toolkit.lean`). -/
theorem drift_height (n : ℕ) (hn : 2 ≤ n) (x : DyckWordN n) :
    (1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ) ≤
      ∑ y : DyckWordN n, (P n x y : ℝ) * (height n y.1 n : ℝ) := by
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hNnat : 0 < numPairs n := Nat.mul_pos (by omega) (by omega)
  have hNpos : (0 : ℝ) < (numPairs n : ℝ) := by exact_mod_cast hNnat
  have hNval : (numPairs n : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
    change ((n * (2 * n - 1) : ℕ) : ℝ) = _
    push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)]
    ring
  -- the four half-word letter counts
  have hsplit1 := card_filter_lt_split (2 * n) n x.1
  have hsplitT := card_filter_le_split (2 * n) n true x.1
  have hsplitF := card_filter_le_split (2 * n) n false x.1
  have htrue := card_true_of_isDyck x.1 x.2
  have htf := card_filter_true_add_false (2 * n) x.1
  have hn1 : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = true).card
      + (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = false).card
      = n := by omega
  have hu2 : (univ.filter fun i : Fin (2 * n) => n ≤ (i : ℕ) ∧ x.1 i = true).card
      = (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = false).card := by
    omega
  have hd2 : (univ.filter fun i : Fin (2 * n) => n ≤ (i : ℕ) ∧ x.1 i = false).card
      = (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = true).card := by
    omega
  -- pair counts as products
  have hA := card_cross_product n (fun i => (i : ℕ) < n ∧ x.1 i = false)
    (fun j => n ≤ (j : ℕ) ∧ x.1 j = true)
  have hB := card_cross_product n (fun i => (i : ℕ) < n ∧ x.1 i = true)
    (fun j => n ≤ (j : ℕ) ∧ x.1 j = false)
  have hsum := sum_height_step_ge n x
  rw [card_pairs n] at hsum
  -- integer arithmetic: `A − B = −n·H`
  have hcast : ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = true).card : ℤ)
      + ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = false).card : ℤ)
      = (n : ℤ) := by exact_mod_cast hn1
  have hmid : height n x.1 n
      = ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = true).card : ℤ)
        - ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = false).card : ℤ) :=
    rfl
  have eA : ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        ((p.1 : ℕ) < n ∧ x.1 p.1 = false) ∧ (n ≤ (p.2 : ℕ) ∧ x.1 p.2 = true)).card : ℤ)
      = ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = false).card : ℤ)
        * ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = false).card : ℤ) := by
    rw [hA, hu2]
    push_cast
    ring
  have eB : ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        ((p.1 : ℕ) < n ∧ x.1 p.1 = true) ∧ (n ≤ (p.2 : ℕ) ∧ x.1 p.2 = false)).card : ℤ)
      = ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = true).card : ℤ)
        * ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = true).card : ℤ) := by
    rw [hB, hd2]
    push_cast
    ring
  have hquad : ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = false).card : ℤ)
        * ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = false).card : ℤ)
      - ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = true).card : ℤ)
        * ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = true).card : ℤ)
      = - ((n : ℤ) * height n x.1 n) := by
    rw [hmid]
    linear_combination
      (((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = false).card : ℤ)
        - ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ x.1 i = true).card : ℤ))
        * hcast
  have hZ : (numPairs n : ℤ) * height n x.1 n - 2 * (n : ℤ) * height n x.1 n
      ≤ ∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
          height n (step n x p.1 p.2).1 n := by
    linarith [hsum, eA, eB, hquad]
  -- pass to `ℝ` and divide by the number of pairs
  have hR : (numPairs n : ℝ) * (height n x.1 n : ℝ)
      - 2 * (n : ℝ) * (height n x.1 n : ℝ)
      ≤ ∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
          ((height n (step n x p.1 p.2).1 n : ℤ) : ℝ) := by
    exact_mod_cast hZ
  rw [sum_P_mul n x (fun y => (height n y.1 n : ℝ)), le_div_iff₀ hNpos]
  calc (1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ) * (numPairs n : ℝ)
      = (numPairs n : ℝ) * (height n x.1 n : ℝ)
        - 2 * (n : ℝ) * (height n x.1 n : ℝ) := by
        rw [hNval]
        field_simp
    _ ≤ _ := hR

end DyckCert
