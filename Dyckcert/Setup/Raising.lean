/-
Raising lemma: swapping a `false` (D-step) at position `i` with a `true`
(U-step) at a later position `j > i` sends Dyck words to Dyck words.

Key identity: for every `k`,
  `height (swapWord w i j) k
     = height w k + 2 * (𝟙[i < k] − 𝟙[j < k])`,
and since `i < j` the correction term is nonnegative, while at `k = 2n`
it vanishes.
-/
import Dyckcert.Setup.Skeleton
namespace DyckCert

open Finset

/-- Bridge lemma: `height` as a single signed sum over all positions. -/
lemma height_eq_sum (n : ℕ) (w : Fin (2 * n) → Bool) (k : ℕ) :
    height n w k =
      ∑ m : Fin (2 * n), if (m : ℕ) < k then (if w m then (1 : ℤ) else -1) else 0 := by
  have hsplit : ∀ m : Fin (2 * n),
      (if (m : ℕ) < k then (if w m then (1 : ℤ) else -1) else 0) =
        (if (m : ℕ) < k ∧ w m = true then (1 : ℤ) else 0) -
          (if (m : ℕ) < k ∧ w m = false then (1 : ℤ) else 0) := by
    intro m
    by_cases h1 : (m : ℕ) < k
    · cases hwm : w m <;> simp [h1]
    · simp [h1]
  have hcongr :
      (∑ m : Fin (2 * n), if (m : ℕ) < k then (if w m then (1 : ℤ) else -1) else 0) =
        ∑ m : Fin (2 * n),
          ((if (m : ℕ) < k ∧ w m = true then (1 : ℤ) else 0) -
            (if (m : ℕ) < k ∧ w m = false then (1 : ℤ) else 0)) :=
    Finset.sum_congr rfl fun m _ => hsplit m
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  rfl

/-- Effect of a transposition on partial heights: if `w i = false` and
`w j = true`, then swapping `i, j` changes `height` at `k` by
`2 * (𝟙[i < k] − 𝟙[j < k])`. -/
theorem height_swapWord (n : ℕ) (w : Fin (2 * n) → Bool) (i j : Fin (2 * n))
    (hne : i ≠ j) (hi : w i = false) (hj : w j = true) (k : ℕ) :
    height n (swapWord n w i j) k =
      height n w k +
        2 * ((if (i : ℕ) < k then (1 : ℤ) else 0) - (if (j : ℕ) < k then (1 : ℤ) else 0)) := by
  -- Step 1: reindex the sum for the swapped word by the involution `swap i j`.
  have hre : height n (swapWord n w i j) k =
      ∑ m : Fin (2 * n),
        if ((Equiv.swap i j m : Fin (2 * n)) : ℕ) < k then
          (if w m then (1 : ℤ) else -1) else 0 := by
    rw [height_eq_sum]
    refine (Fintype.sum_equiv (Equiv.swap i j)
      (fun m : Fin (2 * n) =>
        if ((Equiv.swap i j m : Fin (2 * n)) : ℕ) < k then (if w m then (1 : ℤ) else -1) else 0)
      (fun m : Fin (2 * n) =>
        if (m : ℕ) < k then (if swapWord n w i j m then (1 : ℤ) else -1) else 0)
      fun m => ?_).symm
    simp only [swapWord, Function.comp_apply, Equiv.swap_apply_self]
  -- Step 2: the termwise difference vanishes away from `{i, j}`.
  have key : height n (swapWord n w i j) k - height n w k =
      ∑ m ∈ ({i, j} : Finset (Fin (2 * n))),
        ((if ((Equiv.swap i j m : Fin (2 * n)) : ℕ) < k then (if w m then (1 : ℤ) else -1) else 0) -
          (if (m : ℕ) < k then (if w m then (1 : ℤ) else -1) else 0)) := by
    rw [hre, height_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp only [Equiv.swap_apply_of_ne_of_ne hm.1 hm.2, sub_self]
  -- Step 3: evaluate the two remaining terms.
  simp only [Finset.sum_pair hne, Equiv.swap_apply_left, Equiv.swap_apply_right,
    hi, hj] at key
  by_cases h1 : (i : ℕ) < k <;> by_cases h2 : (j : ℕ) < k <;>
    simp only [h1, h2, if_true, if_false] at key ⊢ <;>
    simp at key ⊢ <;> linarith [key]

/-- The indicator correction `𝟙[a < k] − 𝟙[b < k]` is nonnegative when `a < b`. -/
private lemma indicator_sub_nonneg {a b k : ℕ} (hab : a < b) :
    (0 : ℤ) ≤ (if a < k then (1 : ℤ) else 0) - (if b < k then (1 : ℤ) else 0) := by
  by_cases h2 : b < k
  · have h1 : a < k := lt_trans hab h2
    simp [h1, h2]
  · by_cases h1 : a < k <;> simp [h1, h2]

/-- Partial heights only increase under a raising swap. -/
theorem height_swap_ge {n : ℕ} (w : Fin (2 * n) → Bool) (i j : Fin (2 * n))
    (hij : i < j) (hi : w i = false) (hj : w j = true) (k : ℕ) :
    height n (swapWord n w i j) k ≥ height n w k := by
  have hijk : (i : ℕ) < (j : ℕ) := hij
  rw [height_swapWord n w i j (ne_of_lt hij) hi hj k]
  have hcorr := indicator_sub_nonneg (k := k) hijk
  linarith

/-- **Raising lemma**: swapping a `false` at `i` with a `true` at `j > i`
preserves the Dyck property. -/
theorem isDyck_swap_of_lt {n : ℕ} (w : Fin (2 * n) → Bool) (hw : IsDyck n w)
    (i j : Fin (2 * n)) (hij : i < j) (hi : w i = false) (hj : w j = true) :
    IsDyck n (swapWord n w i j) := by
  have hne : i ≠ j := ne_of_lt hij
  have hijk : (i : ℕ) < (j : ℕ) := hij
  constructor
  · intro k hk
    have h0 := hw.1 k hk
    rw [height_swapWord n w i j hne hi hj k]
    have hcorr := indicator_sub_nonneg (k := k) hijk
    linarith
  · have htot := hw.2
    rw [height_swapWord n w i j hne hi hj (2 * n), if_pos i.isLt, if_pos j.isLt]
    linarith

end DyckCert
