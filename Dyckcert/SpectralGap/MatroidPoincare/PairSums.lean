/-
Pair sums over a basis family and their algebra.

* `pairSum B h = (∑_{x∈B} h x)² − ∑_{x∈B} h x²` (sum over ordered pairs of
  distinct elements), `S1 ℬ h = ∑_B ∑_{x∈B} h x`, `S2 ℬ h = ∑_B pairSum B h`.
* Shift and scaling identities; centred negative correlation implies the
  general form `r |ℬ| S2 ≤ (r − 1) S1²`.
* The co-occurrence kernel `pc ℬ x y` and its row/quadratic-form identities.
* Link identities: `∑_x S2(link x) = (r − 2) S2`, `S1(link x) = (M h)_x`.
-/
import Dyckcert.SpectralGap.MatroidPoincare.Basic
namespace DyckCert
namespace MatroidPoincare

open Finset

variable {α : Type*} [DecidableEq α]

/-- Sum of `h x h y` over ordered pairs of distinct elements of `B`. -/
noncomputable def pairSum (B : Finset α) (h : α → ℝ) : ℝ :=
  (∑ x ∈ B, h x) ^ 2 - ∑ x ∈ B, h x ^ 2

/-- `∑_{B ∈ ℬ} ∑_{x ∈ B} h x`. -/
noncomputable def S1 (ℬ : Finset (Finset α)) (h : α → ℝ) : ℝ := ∑ B ∈ ℬ, ∑ x ∈ B, h x

/-- `∑_{B ∈ ℬ} pairSum B h`. -/
noncomputable def S2 (ℬ : Finset (Finset α)) (h : α → ℝ) : ℝ := ∑ B ∈ ℬ, pairSum B h

/-- Centred negative correlation at rank `r` (for all families over `α`). -/
def NCc (α : Type*) [DecidableEq α] (r : ℕ) : Prop :=
  ∀ ℬ : Finset (Finset α), (∀ B ∈ ℬ, B.card = r) → OneSided.BasisExchange ℬ →
    ∀ h : α → ℝ, S1 ℬ h = 0 → S2 ℬ h ≤ 0

lemma pairSum_eq_sum (B : Finset α) (h : α → ℝ) :
    pairSum B h = ∑ x ∈ B, h x * ∑ y ∈ B.erase x, h y := by
  rw [pairSum, sq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_erase_eq_sub hx]
  ring

omit [DecidableEq α] in
lemma pairSum_shift (B : Finset α) (h : α → ℝ) (t : ℝ) :
    pairSum B (fun x => h x + t)
      = pairSum B h + 2 * ((B.card : ℝ) - 1) * t * ∑ x ∈ B, h x
        + (B.card : ℝ) * ((B.card : ℝ) - 1) * t ^ 2 := by
  have h1 : ∑ x ∈ B, (h x + t) = ∑ x ∈ B, h x + B.card * t := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hpt : ∀ x, (h x + t) ^ 2 = h x ^ 2 + 2 * t * h x + t ^ 2 := fun x => by ring
  have h2 : ∑ x ∈ B, (h x + t) ^ 2 = ∑ x ∈ B, h x ^ 2 + 2 * t * ∑ x ∈ B, h x + B.card * t ^ 2 := by
    simp only [hpt, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  simp only [pairSum]
  rw [h1, h2]
  ring

omit [DecidableEq α] in
lemma pairSum_smul (B : Finset α) (h : α → ℝ) (b : ℝ) :
    pairSum B (fun x => b * h x) = b ^ 2 * pairSum B h := by
  simp only [pairSum, ← mul_sum, mul_pow]
  ring

omit [DecidableEq α] in
lemma pairSum_card_le_one {B : Finset α} (hB : B.card ≤ 1) (h : α → ℝ) : pairSum B h = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with h0 | h1
  · rw [card_eq_zero.mp h0]; simp [pairSum]
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    simp [pairSum]

omit [DecidableEq α] in
lemma S1_shift {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r) (h : α → ℝ) (t : ℝ) :
    S1 ℬ (fun x => h x + t) = S1 ℬ h + r * ℬ.card * t := by
  have key : ∀ B ∈ ℬ, ∑ x ∈ B, (h x + t) = ∑ x ∈ B, h x + r * t := fun B hB => by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hr B hB]
  rw [S1, sum_congr rfl key, sum_add_distrib, sum_const, nsmul_eq_mul, S1]
  ring

omit [DecidableEq α] in
lemma S2_shift {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r) (h : α → ℝ) (t : ℝ) :
    S2 ℬ (fun x => h x + t)
      = S2 ℬ h + 2 * ((r : ℝ) - 1) * t * S1 ℬ h + r * ((r : ℝ) - 1) * ℬ.card * t ^ 2 := by
  simp only [S2, S1]
  rw [sum_congr rfl fun B hB => by rw [pairSum_shift, hr B hB]]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  ring

omit [DecidableEq α] in
lemma S1_smul (ℬ : Finset (Finset α)) (h : α → ℝ) (b : ℝ) :
    S1 ℬ (fun x => b * h x) = b * S1 ℬ h := by
  simp only [S1, ← mul_sum]

omit [DecidableEq α] in
lemma S2_smul (ℬ : Finset (Finset α)) (h : α → ℝ) (b : ℝ) :
    S2 ℬ (fun x => b * h x) = b ^ 2 * S2 ℬ h := by
  simp only [S2, pairSum_smul, ← mul_sum]

omit [DecidableEq α] in
/-- Centred negative correlation gives the general form
`r |ℬ| S2(h) ≤ (r − 1) S1(h)²` (paper: `E[h(x)h(y)] ≤ (E h(x))²`). -/
lemma nc_general {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r)
    (hc : ∀ h : α → ℝ, S1 ℬ h = 0 → S2 ℬ h ≤ 0) (h : α → ℝ) :
    (r : ℝ) * ℬ.card * S2 ℬ h ≤ ((r : ℝ) - 1) * S1 ℬ h ^ 2 := by
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0
    have : S1 ℬ h = 0 := by
      refine sum_eq_zero fun B hB => ?_
      rw [card_eq_zero.mp (hr B hB), sum_empty]
    rw [this]; simp
  rcases Nat.eq_zero_or_pos ℬ.card with hN0 | hNpos
  · rw [card_eq_zero.mp hN0]; simp [S1, S2]
  have hrN : (0 : ℝ) < r * ℬ.card := by positivity
  set t := -(S1 ℬ h / (r * ℬ.card)) with ht
  have h1 : S1 ℬ (fun x => h x + t) = 0 := by
    rw [S1_shift hr, ht]
    field_simp
    ring
  have h2 := hc _ h1
  rw [S2_shift hr] at h2
  have key : (r : ℝ) * ℬ.card * t = -S1 ℬ h := by rw [ht]; field_simp
  have : (r : ℝ) * ℬ.card * (S2 ℬ h + 2 * ((r : ℝ) - 1) * t * S1 ℬ h
      + r * ((r : ℝ) - 1) * ℬ.card * t ^ 2)
      = (r : ℝ) * ℬ.card * S2 ℬ h - ((r : ℝ) - 1) * S1 ℬ h ^ 2 := by
    have e1 : (r : ℝ) * ℬ.card * (2 * ((r : ℝ) - 1) * t * S1 ℬ h)
        = 2 * ((r : ℝ) - 1) * S1 ℬ h * ((r : ℝ) * ℬ.card * t) := by ring
    have e2 : (r : ℝ) * ℬ.card * (r * ((r : ℝ) - 1) * ℬ.card * t ^ 2)
        = ((r : ℝ) - 1) * ((r : ℝ) * ℬ.card * t) ^ 2 := by ring
    rw [mul_add, mul_add, e1, e2, key]
    ring
  have h3 := mul_nonpos_of_nonneg_of_nonpos hrN.le h2
  linarith

/-! ### The co-occurrence kernel -/

/-- The co-occurrence kernel: the number of bases containing `x` and `y ≠ x`. -/
noncomputable def pc (ℬ : Finset (Finset α)) (x y : α) : ℝ :=
  ∑ B ∈ ℬ, if x ∈ B ∧ y ∈ B ∧ y ≠ x then 1 else 0

lemma pc_symm (ℬ : Finset (Finset α)) (x y : α) : pc ℬ x y = pc ℬ y x := by
  unfold pc
  refine sum_congr rfl fun B _ => ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.2.1, h1.1, Ne.symm h1.2.2⟩ h2
  · exact absurd ⟨h2.2.1, h2.1, Ne.symm h2.2.2⟩ h1
  · rfl

lemma pc_nonneg (ℬ : Finset (Finset α)) (x y : α) : 0 ≤ pc ℬ x y :=
  sum_nonneg fun B _ => by split_ifs <;> norm_num

lemma pc_pos_of_cooc {ℬ : Finset (Finset α)} {x y : α} (h : Cooc ℬ x y) : 0 < pc ℬ x y := by
  obtain ⟨B, hB, hx, hy, hxy⟩ := h
  unfold pc
  exact sum_pos' (fun B _ => by split_ifs <;> norm_num)
    ⟨B, hB, by rw [if_pos ⟨hx, hy, Ne.symm hxy⟩]; norm_num⟩

/-- Row of the kernel applied to `h`: it is `S1` of the link at `x`. -/
lemma pc_row (ℬ : Finset (Finset α)) (x : α) (h : α → ℝ) :
    ∑ y ∈ supp ℬ, pc ℬ x y * h y = ∑ B ∈ star ℬ x, ∑ y ∈ B.erase x, h y := by
  simp only [pc, sum_mul]
  rw [sum_comm, star, sum_filter]
  refine sum_congr rfl fun B hB => ?_
  by_cases hxB : x ∈ B
  · rw [if_pos hxB]
    have hpt : ∀ y, (if x ∈ B ∧ y ∈ B ∧ y ≠ x then (1 : ℝ) else 0) * h y
        = if y ∈ B ∧ y ≠ x then h y else 0 := by
      intro y
      by_cases hy : y ∈ B ∧ y ≠ x
      · rw [if_pos ⟨hxB, hy⟩, if_pos hy, one_mul]
      · rw [if_neg (fun h => hy h.2), if_neg hy, zero_mul]
    rw [sum_congr rfl fun y _ => hpt y, ← sum_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨subset_supp hB h2, h2, h1⟩
  · rw [if_neg hxB]
    exact sum_eq_zero fun y _ => by rw [if_neg (fun h => hxB h.1), zero_mul]

lemma pc_rowsum {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r) (x : α) :
    ∑ y ∈ supp ℬ, pc ℬ x y = ((r : ℝ) - 1) * (star ℬ x).card := by
  have h1 := pc_row ℬ x (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h1
  rw [h1]
  have hcard : ∀ B ∈ star ℬ x, (((B.erase x).card : ℕ) : ℝ) = (r : ℝ) - 1 := by
    intro B hB
    rw [mem_star] at hB
    have h2 := card_erase_add_one hB.2
    rw [hr B hB.1] at h2
    have : ((B.erase x).card : ℝ) + 1 = r := by exact_mod_cast h2
    linarith
  rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul]
  ring

lemma S1_eq (ℬ : Finset (Finset α)) (h : α → ℝ) :
    S1 ℬ h = ∑ x ∈ supp ℬ, ((star ℬ x).card : ℝ) * h x := by
  rw [S1, ← sum_star_swap ℬ (fun x _ => h x)]
  exact sum_congr rfl fun x _ => by rw [sum_const, nsmul_eq_mul]

lemma S2_eq (ℬ : Finset (Finset α)) (h : α → ℝ) :
    S2 ℬ h = ∑ x ∈ supp ℬ, ∑ y ∈ supp ℬ, pc ℬ x y * h x * h y := by
  have hx : ∀ x, ∑ y ∈ supp ℬ, pc ℬ x y * h x * h y
      = h x * ∑ B ∈ star ℬ x, ∑ y ∈ B.erase x, h y := by
    intro x
    rw [← pc_row, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [sum_congr rfl fun x _ => hx x, S2]
  simp_rw [pairSum_eq_sum]
  rw [← sum_star_swap ℬ (fun x B => h x * ∑ y ∈ B.erase x, h y)]
  exact sum_congr rfl fun x _ => by rw [mul_sum]

/-! ### Link identities -/

lemma S2_link (ℬ : Finset (Finset α)) (x : α) (h : α → ℝ) :
    S2 (link ℬ x) h = ∑ B ∈ star ℬ x, pairSum (B.erase x) h := by
  rw [S2, link, sum_image (erase_injOn_star ℬ x)]

lemma S1_link (ℬ : Finset (Finset α)) (x : α) (h : α → ℝ) :
    S1 (link ℬ x) h = ∑ B ∈ star ℬ x, ∑ y ∈ B.erase x, h y := by
  rw [S1, link, sum_image (erase_injOn_star ℬ x)]

lemma pairSum_erase_sum (B : Finset α) (h : α → ℝ) :
    ∑ x ∈ B, pairSum (B.erase x) h = ((B.card : ℝ) - 2) * pairSum B h := by
  simp only [pairSum]
  have hpt : ∀ x ∈ B, (∑ y ∈ B.erase x, h y) ^ 2 - ∑ y ∈ B.erase x, h y ^ 2
      = (∑ y ∈ B, h y - h x) ^ 2 - (∑ y ∈ B, h y ^ 2 - h x ^ 2) := fun x hx => by
    rw [sum_erase_eq_sub hx, sum_erase_eq_sub hx]
  rw [sum_congr rfl hpt]
  have e : ∀ x, (∑ y ∈ B, h y - h x) ^ 2 - (∑ y ∈ B, h y ^ 2 - h x ^ 2)
      = ((∑ y ∈ B, h y) ^ 2 - ∑ y ∈ B, h y ^ 2) - 2 * (∑ y ∈ B, h y) * h x
        + 2 * h x ^ 2 := fun x => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  ring

/-- Summing the link pair sums: `∑_x S2(link x) = (r − 2) S2`. -/
lemma sum_S2_link {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r) (h : α → ℝ) :
    ∑ x ∈ supp ℬ, S2 (link ℬ x) h = ((r : ℝ) - 2) * S2 ℬ h := by
  simp only [S2_link]
  rw [sum_star_swap ℬ (fun x B => pairSum (B.erase x) h), S2, mul_sum]
  exact sum_congr rfl fun B hB => by rw [pairSum_erase_sum, hr B hB]

end MatroidPoincare
end DyckCert
