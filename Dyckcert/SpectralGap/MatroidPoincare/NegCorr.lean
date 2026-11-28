/-
Negative correlation of two distinct elements of a uniform
basis (paper, Appendix A, "Proof of (deletion): two random elements"):
for every rank `r` and every `h` with `S1 ℬ h = 0`, `S2 ℬ h ≤ 0`.

* rank `≤ 1`: no pairs;
* rank `2`: the parallel classes; `S2(u) ≤ (∑_U u)²` plus the one-positive-
  direction trick;
* rank `≥ 3`: links have the property (induction), giving `P ≤ P²`; then the
  abstract trickle-down lemma `rayleigh_nonpos`.
-/
import Dyckcert.SpectralGap.MatroidPoincare.PairSums
import Dyckcert.SpectralGap.MatroidPoincare.Rayleigh
namespace DyckCert
namespace MatroidPoincare

open Finset

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
lemma sum_filter_rel_swap (U : Finset α) (R : α → α → Prop) [DecidableRel R] (g : α → ℝ) :
    ∑ x ∈ U, ∑ y ∈ U.filter (R x), g y
      = ∑ y ∈ U, ((U.filter (fun x => R x y)).card : ℝ) * g y := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

omit [DecidableEq α] in
/-- An equivalence kernel is positive semidefinite (sum over classes of squares). -/
lemma equiv_kernel_nonneg (U : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hrefl : ∀ x ∈ U, R x x) (hsymm : ∀ x ∈ U, ∀ y ∈ U, R x y → R y x)
    (htrans : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, R x y → R y z → R x z) (w : α → ℝ) :
    0 ≤ ∑ x ∈ U, ∑ y ∈ U, if R x y then w x * w y else 0 := by
  have hcls : ∀ x ∈ U, ∀ y ∈ U, R x y → U.filter (R x) = U.filter (R y) := by
    intro x hx y hy hxy
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨hz, hxz⟩; exact ⟨hz, htrans y hy x hx z hz (hsymm x hx y hy hxy) hxz⟩
    · rintro ⟨hz, hyz⟩; exact ⟨hz, htrans x hx y hy z hz hxy hyz⟩
  have hcol : ∀ y ∈ U, U.filter (fun x => R x y) = U.filter (R y) := by
    intro y hy
    ext z
    simp only [mem_filter]
    exact ⟨fun ⟨hz, h⟩ => ⟨hz, hsymm z hz y hy h⟩, fun ⟨hz, h⟩ => ⟨hz, hsymm y hy z hz h⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : α → ℝ, s = fun x => ∑ y ∈ U.filter (R x), w y := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : α → ℝ, k = fun x => ((U.filter (R x)).card : ℝ) := ⟨_, rfl⟩
  have hkpos : ∀ x ∈ U, 0 < k x := by
    intro x hx
    rw [hk]
    simp only
    exact_mod_cast card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hrefl x hx⟩⟩
  have h1 : ∑ x ∈ U, ∑ y ∈ U, (if R x y then w x * w y else 0) = ∑ x ∈ U, w x * s x := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, hs, mul_sum]
  have h2 : ∑ x ∈ U, s x ^ 2 / k x = ∑ x ∈ U, w x * s x := by
    have e1 : ∀ x ∈ U, s x ^ 2 / k x = ∑ y ∈ U.filter (R x), w y * (s y / k y) := by
      intro x hx
      have : s x ^ 2 / k x = (∑ y ∈ U.filter (R x), w y) * (s x / k x) := by
        rw [← congrFun hs x]; ring
      rw [this, sum_mul]
      refine sum_congr rfl fun y hy => ?_
      have hy' := mem_filter.mp hy
      have hsy : s x = s y := by rw [hs]; simp only; rw [hcls x hx y hy'.1 hy'.2]
      have hky : k x = k y := by rw [hk]; simp only; rw [hcls x hx y hy'.1 hy'.2]
      rw [hsy, hky]
    rw [sum_congr rfl e1, sum_filter_rel_swap]
    refine sum_congr rfl fun y hy => ?_
    rw [hcol y hy]
    have hky := hkpos y hy
    have : ((U.filter (R y)).card : ℝ) = k y := by rw [hk]
    rw [this]
    field_simp
  rw [h1, ← h2]
  exact sum_nonneg fun x hx => div_nonneg (sq_nonneg _) (hkpos x hx).le

/-- In rank `≤ 1` there are no pairs. -/
lemma nc_rank_le_one {r : ℕ} (hr1 : r ≤ 1) : NCc α r := by
  intro ℬ hr _ h _
  rw [S2]
  exact le_of_eq (sum_eq_zero fun B hB => pairSum_card_le_one (by rw [hr B hB]; exact hr1) h)

lemma eq_pair_of_card_two {B : Finset α} (hB : B.card = 2) {x y : α} (hx : x ∈ B) (hy : y ∈ B)
    (hxy : x ≠ y) : B = {x, y} := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [hB, card_pair hxy]

open Classical in
lemma pc_rank2 {ℬ : Finset (Finset α)} (hr : ∀ B ∈ ℬ, B.card = 2) (x y : α) :
    pc ℬ x y = if Cooc ℬ x y then 1 else 0 := by
  unfold pc
  rw [sum_boole]
  split_ifs with hc
  · obtain ⟨B, hB, hx, hy, hxy⟩ := hc
    have hBeq := eq_pair_of_card_two (hr B hB) hx hy hxy
    have hfil : ℬ.filter (fun B => x ∈ B ∧ y ∈ B ∧ y ≠ x) = {B} := by
      ext C
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hC, hxC, hyC, _⟩
        rw [eq_pair_of_card_two (hr C hC) hxC hyC hxy, hBeq]
      · rintro rfl
        exact ⟨hB, hx, hy, Ne.symm hxy⟩
    rw [hfil, card_singleton]
    norm_num
  · have hfil : ℬ.filter (fun B => x ∈ B ∧ y ∈ B ∧ y ≠ x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro C hC ⟨hx, hy, hyx⟩
      exact hc ⟨C, hC, hx, hy, Ne.symm hyx⟩
    rw [hfil, card_empty]
    norm_num

/-- **Rank two** (paper: "In rank two, all ordered pairs across classes are
equally likely ... nonpositive on the hyperplane"). -/
theorem nc_rank2 : NCc α 2 := by
  classical
  intro ℬ hr hex h hS1
  -- the "cannot occur together" relation is an equivalence on the support
  have hrefl : ∀ x ∈ supp ℬ, ¬ Cooc ℬ x x := fun x _ ⟨_, _, _, _, hxx⟩ => hxx rfl
  have hsymm : ∀ x ∈ supp ℬ, ∀ y ∈ supp ℬ, ¬ Cooc ℬ x y → ¬ Cooc ℬ y x :=
    fun x _ y _ hxy ⟨B, hB, hy, hx, hne⟩ => hxy ⟨B, hB, hx, hy, Ne.symm hne⟩
  have htrans : ∀ x ∈ supp ℬ, ∀ y ∈ supp ℬ, ∀ z ∈ supp ℬ,
      ¬ Cooc ℬ x y → ¬ Cooc ℬ y z → ¬ Cooc ℬ x z := by
    intro x _ y hy z _ hxy hyz ⟨B, hB, hx, hz, hxz⟩
    by_cases h1 : x = y
    · subst h1; exact hyz ⟨B, hB, hx, hz, hxz⟩
    by_cases h2 : y = z
    · subst h2; exact hxy ⟨B, hB, hx, hz, hxz⟩
    obtain ⟨C, hC, hyC, hxC | hzC⟩ := exists_common_of_pair hr hex hB hx hz hxz (mem_supp.mp hy)
    · exact hxy ⟨C, hC, hxC, hyC, h1⟩
    · exact hyz ⟨C, hC, hyC, hzC, h2⟩
  -- claim 1: `S2 u ≤ (∑_U u)²`
  have claim1 : ∀ u : α → ℝ, S2 ℬ u ≤ (∑ x ∈ supp ℬ, u x) ^ 2 := by
    intro u
    have hR := equiv_kernel_nonneg (supp ℬ) (fun x y => ¬ Cooc ℬ x y) hrefl hsymm htrans u
    rw [S2_eq, sq, sum_mul_sum]
    have hsplit : ∑ x ∈ supp ℬ, ∑ y ∈ supp ℬ, u x * u y
        = ∑ x ∈ supp ℬ, ∑ y ∈ supp ℬ, pc ℬ x y * u x * u y
          + ∑ x ∈ supp ℬ, ∑ y ∈ supp ℬ, (if ¬ Cooc ℬ x y then u x * u y else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [pc_rank2 hr]
      split_ifs <;> ring
    linarith
  -- the one-positive-direction trick
  set a := ∑ x ∈ supp ℬ, h x with ha
  set b := -((supp ℬ).card : ℝ) with hb
  have hl : ∑ x ∈ supp ℬ, (b * h x + a) = 0 := by
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← ha, hb]
    ring
  have h1 := claim1 (fun x => b * h x + a)
  rw [hl] at h1
  have hsh := S2_shift hr (fun x => b * h x) a
  rw [hsh, S1_smul, hS1, S2_smul] at h1
  have hN : (0 : ℝ) ≤ ℬ.card := Nat.cast_nonneg _
  have hb2 : b ^ 2 * S2 ℬ h ≤ 0 := by
    have : (0 : ℝ) ≤ (2 : ℕ) * ((2 : ℕ) - 1 : ℝ) * ℬ.card * a ^ 2 := by
      push_cast; positivity
    nlinarith
  by_cases hU : (supp ℬ).card = 0
  · rw [S2_eq, card_eq_zero.mp hU]
    simp
  · have hbpos : 0 < b ^ 2 := by
      rw [hb, neg_sq]
      have : (0 : ℝ) < (supp ℬ).card := by exact_mod_cast Nat.pos_of_ne_zero hU
      exact pow_pos this 2
    by_contra hc
    push Not at hc
    have := mul_pos hbpos hc
    linarith

omit [DecidableEq α] in
lemma sum_coe_sort₂ (U : Finset α) (f : α → α → ℝ) :
    ∑ x : U, ∑ y : U, f x.1 y.1 = ∑ x ∈ U, ∑ y ∈ U, f x y := by
  rw [← sum_coe_sort U (fun x => ∑ y ∈ U, f x y)]
  exact sum_congr rfl fun x _ => sum_coe_sort U (f x.1)

lemma one_le_card_star {ℬ : Finset (Finset α)} {x : α} (hx : x ∈ supp ℬ) :
    (1 : ℝ) ≤ (star ℬ x).card := by
  obtain ⟨B, hB, hxB⟩ := mem_supp.mp hx
  exact_mod_cast card_pos.mpr ⟨B, mem_star.mpr ⟨hB, hxB⟩⟩

/-- The local inequality `P ≤ P²` (paper: `E[g(y)g(z) | x] ≤ (E[g(y) | x])²`,
summed over `x`), from negative correlation in the links. -/
lemma local_ineq {r : ℕ} (hr3 : 3 ≤ r) (ih : NCc α (r - 1)) {ℬ : Finset (Finset α)}
    (hr : ∀ B ∈ ℬ, B.card = r) (hex : OneSided.BasisExchange ℬ) (g : α → ℝ) :
    ((r : ℝ) - 1) * S2 ℬ g
      ≤ ∑ x ∈ supp ℬ, (S1 (link ℬ x) g) ^ 2 / (star ℬ x).card := by
  have hcast : (((r - 1 : ℕ)) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hx : ∀ x ∈ supp ℬ, ((r : ℝ) - 1) * S2 (link ℬ x) g
      ≤ ((r : ℝ) - 2) * ((S1 (link ℬ x) g) ^ 2 / (star ℬ x).card) := by
    intro x hx
    have hgen := nc_general (link_card hr x)
      (fun g' hg' => ih (link ℬ x) (link_card hr x) (link_exchange hex x) g' hg') g
    rw [card_link, hcast] at hgen
    have hn := one_le_card_star hx
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith
  have hsum := sum_le_sum hx
  rw [← mul_sum, sum_S2_link hr, ← mul_sum] at hsum
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    linarith
  refine le_of_mul_le_mul_left ?_ hr2
  linarith

/-- **Rank `≥ 3`**: trickle-down from the links (paper: "`λ E[g²] ≤ λ² E[g²]`
... only constants have `λ = 1`"). -/
theorem nc_step {r : ℕ} (hr3 : 3 ≤ r) (ih : NCc α (r - 1)) : NCc α r := by
  intro ℬ hr hex h hS1
  have hloc := local_ineq hr3 ih hr hex
  have hw : ∀ x : supp ℬ, (1 : ℝ) ≤ (star ℬ x.1).card := fun x => one_le_card_star x.2
  have hrow : ∀ x : supp ℬ, ∑ y : supp ℬ, pc ℬ x.1 y.1 = ((r : ℝ) - 1) * (star ℬ x.1).card := by
    intro x
    rw [sum_coe_sort (supp ℬ) (fun y => pc ℬ x.1 y), pc_rowsum hr]
  have hconn : ∀ x y : supp ℬ, x = y ∨ 0 < pc ℬ x.1 y.1 ∨
      ∃ z : supp ℬ, 0 < pc ℬ x.1 z.1 ∧ 0 < pc ℬ z.1 y.1 := by
    intro x y
    rcases cooc_conn hr hex (by omega) x.2 y.2 with h1 | h1 | ⟨z, h1, h2⟩
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Or.inl (pc_pos_of_cooc h1))
    · have hzU : z ∈ supp ℬ := by
        obtain ⟨B, hB, _, hzB, _⟩ := h1
        exact subset_supp hB hzB
      exact Or.inr (Or.inr ⟨⟨z, hzU⟩, pc_pos_of_cooc h1, pc_pos_of_cooc h2⟩)
  have hloc' : ∀ v : supp ℬ → ℝ, ((r : ℝ) - 1) * qF (fun x y : supp ℬ => pc ℬ x.1 y.1) v
      ≤ ∑ x : supp ℬ, (∑ y : supp ℬ, pc ℬ x.1 y.1 * v y) ^ 2 / (star ℬ x.1).card := by
    intro v
    set g : α → ℝ := fun a => if ha : a ∈ supp ℬ then v ⟨a, ha⟩ else 0 with hg
    have hv : v = fun x => g x.1 := by
      funext x
      simp [hg, x.2]
    rw [hv, qF, sum_coe_sort₂ (supp ℬ) (fun x y => pc ℬ x y * g x * g y), ← S2_eq]
    have hrw : ∀ x : supp ℬ, (∑ y : supp ℬ, pc ℬ x.1 y.1 * g y.1) ^ 2 / (star ℬ x.1).card
        = (S1 (link ℬ x.1) g) ^ 2 / (star ℬ x.1).card := by
      intro x
      rw [sum_coe_sort (supp ℬ) (fun y => pc ℬ x.1 y * g y), pc_row, S1_link]
    rw [sum_congr rfl fun x _ => hrw x,
      sum_coe_sort (supp ℬ) (fun x => (S1 (link ℬ x) g) ^ 2 / (star ℬ x).card)]
    exact hloc g
  have hlin : lin (fun x : supp ℬ => ((star ℬ x.1).card : ℝ)) (fun x => h x.1) = 0 := by
    rw [lin, sum_coe_sort (supp ℬ) (fun x => ((star ℬ x).card : ℝ) * h x), ← S1_eq, hS1]
  have hmain := rayleigh_nonpos (fun x : supp ℬ => ((star ℬ x.1).card : ℝ))
    (fun x y : supp ℬ => pc ℬ x.1 y.1) ((r : ℝ) - 1) hw (fun x y => pc_symm ℬ x.1 y.1)
    (fun x y => pc_nonneg ℬ x.1 y.1) hrow hconn hloc' (fun x => h x.1) hlin
  rw [qF, sum_coe_sort₂ (supp ℬ) (fun x y => pc ℬ x y * h x * h y), ← S2_eq] at hmain
  exact hmain

/-- **Negative correlation in every rank.** -/
theorem nc_all (r : ℕ) : NCc α r := by
  induction r with
  | zero => exact nc_rank_le_one (by norm_num)
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact nc_rank_le_one (by norm_num)
      · exact nc_rank2
    · exact nc_step (by omega) (by simpa using ih)

end MatroidPoincare
end DyckCert
