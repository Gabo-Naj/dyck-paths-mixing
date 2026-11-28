/-
One cut `k`.

Given `H_k = h`, the prefix (positions `< k`) and the suffix (positions `≥ k`)
are independent: the class `{H_k = h}` is the rectangle
`{prefixes ending at h} × {suffixes starting at h}` (`glue_isDyck`).  Hence
the product variance inequality (`cut_product`):
`∑ (f − E[f|H_k])² ≤ ∑ (f − E[f|prefix])² + ∑ (f − E[f|suffix])²`.
-/
import Dyckcert.SpectralGap.AllCut.Prod
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques Marginals

variable {n : ℕ}

/-- The prefix key at cut `k`: the up-steps among positions `< k`. -/
def preKey (n k : ℕ) (x : DyckWordN n) : Finset (Fin (2 * n)) :=
  (upSet n x).filter fun i => (i : ℕ) < k

/-- The suffix key at cut `k` (positions `≥ k`), via the reverse complement. -/
def sufKey (n k : ℕ) (x : DyckWordN n) : Finset (Fin (2 * n)) :=
  preKey n (2 * n - k) (rcDyck n x)

lemma preKey_eq_iff (k : ℕ) (x y : DyckWordN n) :
    preKey n k x = preKey n k y ↔ ∀ i : Fin (2 * n), (i : ℕ) < k → x.1 i = y.1 i := by
  constructor
  · intro h i hi
    have hiff : i ∈ preKey n k x ↔ i ∈ preKey n k y := by rw [h]
    simp only [preKey, mem_filter, mem_upSet] at hiff
    cases hx : x.1 i <;> cases hy : y.1 i <;> simp_all
  · intro h
    ext i
    simp only [preKey, mem_filter, mem_upSet]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← h i h2]; exact h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h i h2]; exact h1, h2⟩

lemma sufKey_eq_iff (k : ℕ) (hk : k ≤ 2 * n) (x y : DyckWordN n) :
    sufKey n k x = sufKey n k y ↔ ∀ j : Fin (2 * n), k ≤ (j : ℕ) → x.1 j = y.1 j := by
  unfold sufKey
  rw [preKey_eq_iff]
  simp only [rcDyck, rcWord]
  constructor
  · intro h j hj
    have hj2 := j.isLt
    have := h (Fin.rev j) (by rw [Fin.val_rev]; omega)
    rw [Fin.rev_rev] at this
    cases hx : x.1 j <;> cases hy : y.1 j <;> simp_all
  · intro h i hi
    have hi2 := i.isLt
    rw [h (Fin.rev i) (by rw [Fin.val_rev]; omega)]

/-! ## Heights of prefixes and suffixes -/

/-- The signed step `±1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

lemma height_eq_sum' (w : Fin (2 * n) → Bool) (k : ℕ) :
    height n w k = ∑ m : Fin (2 * n), if (m : ℕ) < k then sgn (w m) else 0 :=
  height_eq_sum n w k

lemma height_congr_lt (k : ℕ) (w w' : Fin (2 * n) → Bool)
    (h : ∀ i : Fin (2 * n), (i : ℕ) < k → w i = w' i) : height n w k = height n w' k := by
  rw [height_eq_sum', height_eq_sum']
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [h m hm]
  · rfl

/-- Height at a later cut `t ≥ k` as the height at `k` plus the middle steps. -/
lemma height_split (w : Fin (2 * n) → Bool) {k t : ℕ} (hkt : k ≤ t) :
    height n w t = height n w k +
      ∑ m : Fin (2 * n), if k ≤ (m : ℕ) ∧ (m : ℕ) < t then sgn (w m) else 0 := by
  rw [height_eq_sum', height_eq_sum', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h1 : (m : ℕ) < k
  · have h2 : (m : ℕ) < t := by omega
    simp [h1, h2]
  · by_cases h2 : (m : ℕ) < t
    · simp [h1, h2, not_lt.mp h1]
    · simp [h1, h2]

/-- For a Dyck word the height at `k` is determined by the suffix. -/
lemma height_eq_neg_suffix (x : DyckWordN n) (k : ℕ) (hk : k ≤ 2 * n) :
    height n x.1 k
      = -∑ m : Fin (2 * n), if k ≤ (m : ℕ) ∧ (m : ℕ) < 2 * n then sgn (x.1 m) else 0 := by
  have h := height_split x.1 hk
  rw [x.2.2] at h
  linarith

/-! ## Gluing a prefix and a suffix of equal height -/

/-- The word with the prefix of `x` (positions `< k`) and the suffix of `y`. -/
def glue (k : ℕ) (x y : DyckWordN n) : Fin (2 * n) → Bool :=
  fun i => if (i : ℕ) < k then x.1 i else y.1 i

lemma height_glue_of_le (k : ℕ) (x y : DyckWordN n) {t : ℕ} (ht : t ≤ k) :
    height n (glue k x y) t = height n x.1 t :=
  height_congr_lt t _ _ fun i hi => by simp [glue, show (i : ℕ) < k by omega]

lemma height_glue_of_ge (k : ℕ) (x y : DyckWordN n) (h : height n x.1 k = height n y.1 k)
    {t : ℕ} (ht : k ≤ t) : height n (glue k x y) t = height n y.1 t := by
  rw [height_split _ ht, height_split y.1 ht, height_glue_of_le k x y le_rfl, h]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · simp [glue, not_lt.mpr hm.1]
  · rfl

lemma glue_isDyck (k : ℕ) (x y : DyckWordN n) (h : height n x.1 k = height n y.1 k) :
    IsDyck n (glue k x y) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases le_total t k with htk | hkt
    · rw [height_glue_of_le k x y htk]; exact x.2.1 t ht
    · rw [height_glue_of_ge k x y h hkt]; exact y.2.1 t ht
  · rcases le_total (2 * n) k with htk | hkt
    · rw [height_glue_of_le k x y htk]; exact x.2.2
    · rw [height_glue_of_ge k x y h hkt]; exact y.2.2

/-- **Product variance at one cut** (first step of Lemma `allcutbudget`). -/
theorem cut_product (k : ℕ) (hk : k ≤ 2 * n) (f : DyckWordN n → ℝ) :
    ∑ x, (f x - condAvg n (fun y : DyckWordN n => height n y.1 k) f x) ^ 2
      ≤ ∑ x, (f x - condAvg n (preKey n k) f x) ^ 2
        + ∑ x, (f x - condAvg n (sufKey n k) f x) ^ 2 := by
  refine product_variance _ _ _ ?_ ?_ ?_ ?_ f
  · intro x y h
    exact height_congr_lt k _ _ ((preKey_eq_iff k x y).mp h)
  · intro x y h
    have h' := (sufKey_eq_iff k hk x y).mp h
    rw [height_eq_neg_suffix x k hk, height_eq_neg_suffix y k hk]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [h' m hm.1]
    · rfl
  · intro x y h1 h2
    apply Subtype.ext
    funext i
    by_cases hi : (i : ℕ) < k
    · exact (preKey_eq_iff k x y).mp h1 i hi
    · exact (sufKey_eq_iff k hk x y).mp h2 i (not_lt.mp hi)
  · intro x y h
    refine ⟨⟨glue k x y, glue_isDyck k x y h⟩, ?_, ?_⟩
    · exact (preKey_eq_iff k _ x).mpr fun i hi => by simp [glue, hi]
    · exact (sufKey_eq_iff k hk _ y).mpr fun j hj => by simp [glue, not_lt.mpr hj]

end AllCut
end DyckCert
