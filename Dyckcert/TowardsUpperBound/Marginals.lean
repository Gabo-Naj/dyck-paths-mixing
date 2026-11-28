/-
Paper §`sec:bridge` (Lemma `lem:counts`, eq. `eq:marginals`): identification of
the prefix/suffix **atoms** of `Dyckcert/Setup/Toolkit.lean` (`prefixKey`,
`suffixKey`, built from `upRank` and `rcWord`) with the lattice-path **counts**
of `Dyckcert/TowardsUpperBound/Bridge.lean` (`ballot`, `bridge`).

This is the layer that lets the correlation estimate of
`Dyckcert/TowardsUpperBound/Correlation.lean` (`log_Rratio_le`) be fed into the conditional
two-ended entropy bound `TwoEnded.twoEnded_entropy_bound_of`.
-/
import Dyckcert.TowardsUpperBound.TwoEnded
namespace DyckCert
namespace Marginals

open Finset
open TwoEnded Bridge

/-! ## Elementary facts about `upCount` and `prefLen` -/

/-- One more position can carry at most one more up-step. -/
lemma upCount_succ_le (n : ℕ) (w : Fin (2 * n) → Bool) (t : ℕ) :
    upCount n w (t + 1) ≤ upCount n w t + 1 := by
  classical
  have hsub : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < t + 1 ∧ w i = true)
      ⊆ (univ.filter fun i : Fin (2 * n) => (i : ℕ) < t ∧ w i = true) ∪
        (univ.filter fun i : Fin (2 * n) => (i : ℕ) = t) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, Finset.mem_union] at hi ⊢
    rcases Nat.lt_or_ge (i : ℕ) t with h | h
    · exact Or.inl ⟨h, hi.2⟩
    · exact Or.inr (by omega)
  have hone : (univ.filter fun i : Fin (2 * n) => (i : ℕ) = t).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact Fin.ext (ha.trans hb.symm)
  calc upCount n w (t + 1) ≤ _ := Finset.card_le_card hsub
    _ ≤ (univ.filter fun i : Fin (2 * n) => (i : ℕ) < t ∧ w i = true).card
        + (univ.filter fun i : Fin (2 * n) => (i : ℕ) = t).card := Finset.card_union_le _ _
    _ ≤ upCount n w t + 1 := by unfold upCount; omega

@[simp] lemma upCount_zero (n : ℕ) (w : Fin (2 * n) → Bool) : upCount n w 0 = 0 := by
  simp [upCount]

/-- Below `prefLen` the up-count is still `< s`. -/
lemma upCount_lt_of_lt_prefLen (n s : ℕ) (w : Fin (2 * n) → Bool) {t : ℕ}
    (ht : t < prefLen n s w) : upCount n w t < s := by
  by_contra hcon
  have hmem : t ∈ {t : ℕ | s ≤ upCount n w t} := not_lt.mp hcon
  have hle := Nat.sInf_le hmem
  simp only [prefLen] at ht
  omega

/-- **`prefLen` is exact**: the prefix through the `s`-th up-step carries
exactly `s` up-steps. -/
lemma upCount_prefLen (n s : ℕ) (w : Fin (2 * n) → Bool)
    (hs : s ≤ (univ.filter fun i : Fin (2 * n) => w i = true).card) :
    upCount n w (prefLen n s w) = s := by
  have hge := prefLen_spec n s w hs
  rcases Nat.eq_zero_or_pos (prefLen n s w) with h0 | hpos
  · rw [h0] at hge ⊢
    simp only [upCount_zero] at hge ⊢
    omega
  · obtain ⟨L, hL⟩ : ∃ L, prefLen n s w = L + 1 := ⟨prefLen n s w - 1, by omega⟩
    have h1 : upCount n w L < s := upCount_lt_of_lt_prefLen n s w (by omega)
    have h2 := upCount_succ_le n w L
    rw [hL] at hge ⊢
    omega

/-- A Dyck word has exactly `n` up-steps. -/
lemma card_up_eq (n : ℕ) (w : Fin (2 * n) → Bool) (hw : IsDyck n w) :
    (univ.filter fun i : Fin (2 * n) => w i = true).card = n := by
  have h1 := ((isDyck_iff n w).mp hw).1
  have h2 := count_take_ofFn_bool w true (2 * n)
  have hfull : (List.ofFn w).take (2 * n) = List.ofFn w :=
    List.take_of_length_le (by rw [List.length_ofFn])
  rw [hfull, h1] at h2
  have h3 : (univ.filter fun j : Fin (2 * n) => (j : ℕ) < 2 * n ∧ w j = true)
      = univ.filter fun j : Fin (2 * n) => w j = true := by
    apply Finset.filter_congr
    intro j _
    simp [j.isLt]
  rw [h3] at h2
  exact h2.symm

/-- `upRank` is `upCount` one step further along. -/
lemma upRank_eq_upCount (n : ℕ) (x : DyckWordN n) (i : Fin (2 * n)) :
    upRank n x i = upCount n x.1 ((i : ℕ) + 1) := by
  unfold upRank upCount
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, Fin.le_def]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-! ## The prefix atom is the prefix -/

/-- **The atom, unpacked**: `prefixKey n s x` is exactly the set of up-step
positions strictly inside the prefix of length `prefLen n s x.1`. -/
lemma mem_prefixKey_iff (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) (i : Fin (2 * n)) :
    i ∈ prefixKey n s x ↔ ((i : ℕ) < prefLen n s x.1 ∧ x.1 i = true) := by
  classical
  have hup : s ≤ (univ.filter fun j : Fin (2 * n) => x.1 j = true).card := by
    rw [card_up_eq n x.1 x.2]; exact hs
  have hL := upCount_prefLen n s x.1 hup
  set L := prefLen n s x.1 with hLdef
  simp only [prefixKey, mem_filter, mem_univ, true_and, upRank_eq_upCount]
  constructor
  · rintro ⟨hxi, hle⟩
    refine ⟨?_, hxi⟩
    by_contra hcon
    push_neg at hcon
    have hins : insert i (univ.filter fun j : Fin (2 * n) => (j : ℕ) < L ∧ x.1 j = true)
        ⊆ univ.filter fun j : Fin (2 * n) => (j : ℕ) < (i : ℕ) + 1 ∧ x.1 j = true := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [hxi]
      · simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact ⟨by omega, hj.2⟩
    have hnotmem : i ∉ univ.filter fun j : Fin (2 * n) => (j : ℕ) < L ∧ x.1 j = true := by
      simp only [mem_filter, mem_univ, true_and, not_and]
      intro h; omega
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hnotmem] at hcard
    unfold upCount at hL hle
    omega
  · rintro ⟨hi, hxi⟩
    refine ⟨hxi, ?_⟩
    have hmono := upCount_mono n x.1 (show (i : ℕ) + 1 ≤ L by omega)
    omega

/-- `s` up-steps are always available in a Dyck word when `s ≤ n`. -/
lemma up_avail (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    s ≤ (univ.filter fun j : Fin (2 * n) => x.1 j = true).card := by
  rw [card_up_eq n x.1 x.2]; exact hs

lemma prefLen_le_length (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    prefLen n s x.1 ≤ 2 * n := by
  refine Nat.sInf_le ?_
  show s ≤ upCount n x.1 (2 * n)
  rw [upCount_full]
  exact up_avail n s x hs

/-- The prefix through the `s`-th up-step has at most `2s` letters (it has `s`
up-steps and, by nonnegativity, at most `s` down-steps). -/
lemma prefLen_le_two_mul (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    prefLen n s x.1 ≤ 2 * s := by
  have hL2n := prefLen_le_length n s x hs
  have hcnt := upCount_prefLen n s x.1 (up_avail n s x hs)
  set L := prefLen n s x.1 with hLdef
  have ht : ((List.ofFn x.1).take L).count true = s := by
    rw [count_take_ofFn_bool]; exact hcnt
  have hlen : ((List.ofFn x.1).take L).length = L := by
    rw [List.length_take, List.length_ofFn]; omega
  have hsum := count_true_add_count_false ((List.ofFn x.1).take L)
  rw [hlen] at hsum
  have hh := x.2.1 L (by omega)
  rw [height_eq_counts] at hh
  omega

lemma upCount_congr (n : ℕ) (v w : Fin (2 * n) → Bool) (t : ℕ)
    (h : ∀ i : Fin (2 * n), (i : ℕ) < t → v i = w i) :
    upCount n v t = upCount n w t := by
  unfold upCount
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h j h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h j h1]; exact h2⟩

lemma upCount_succ_of_false (n : ℕ) (w : Fin (2 * n) → Bool) (t : ℕ) (ht : t < 2 * n)
    (hw : w ⟨t, ht⟩ = false) : upCount n w (t + 1) = upCount n w t := by
  unfold upCount
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases Nat.lt_or_ge (j : ℕ) t with hj | hj
    · exact hj
    · exfalso
      have hje : j = (⟨t, ht⟩ : Fin (2 * n)) := by
        apply Fin.ext
        show (j : ℕ) = t
        omega
      rw [hje, hw] at h2
      exact Bool.false_ne_true h2
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

@[simp] lemma prefLen_zero (n : ℕ) (w : Fin (2 * n) → Bool) : prefLen n 0 w = 0 :=
  Nat.le_zero.mp (Nat.sInf_le (Nat.zero_le _))

lemma prefLen_pos (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) (hs1 : 1 ≤ s) :
    0 < prefLen n s x.1 := by
  have hcnt := upCount_prefLen n s x.1 (up_avail n s x hs)
  by_contra hc
  rw [show prefLen n s x.1 = 0 by omega, upCount_zero] at hcnt
  omega

/-- The last letter of the prefix through the `s`-th up-step is an up-step. -/
lemma prefLen_sub_one_true (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n)
    (i : Fin (2 * n)) (hi : (i : ℕ) + 1 = prefLen n s x.1) : x.1 i = true := by
  have hcnt := upCount_prefLen n s x.1 (up_avail n s x hs)
  by_contra hc
  have hfalse : x.1 ⟨(i : ℕ), i.isLt⟩ = false := by
    rw [Fin.eta]; exact Bool.eq_false_iff.mpr hc
  have h1 := upCount_succ_of_false n x.1 (i : ℕ) i.isLt hfalse
  have h2 := upCount_lt_of_lt_prefLen n s x.1 (t := (i : ℕ)) (by omega)
  rw [hi] at h1
  omega

/-! ## Prefix lists -/

/-- Two words agree on their length-`L` prefixes iff they agree pointwise
below `L`. -/
lemma take_ofFn_eq_iff (n L : ℕ) (v w : Fin (2 * n) → Bool) (hL : L ≤ 2 * n) :
    (List.ofFn v).take L = (List.ofFn w).take L ↔
      ∀ i : Fin (2 * n), (i : ℕ) < L → v i = w i := by
  have hlen : ∀ u : Fin (2 * n) → Bool, ((List.ofFn u).take L).length = L := by
    intro u; rw [List.length_take, List.length_ofFn]; omega
  have hget : ∀ (u : Fin (2 * n) → Bool) (j : ℕ) (hj : j < ((List.ofFn u).take L).length),
      ((List.ofFn u).take L)[j] = u ⟨j, by rw [hlen] at hj; omega⟩ := by
    intro u j hj
    rw [List.getElem_take, List.getElem_ofFn]
  constructor
  · intro h i hi
    have h1 : (i : ℕ) < ((List.ofFn v).take L).length := by rw [hlen]; exact hi
    have h2 := List.getElem_of_eq h h1
    rw [hget v (i : ℕ) h1, hget w (i : ℕ) (by rw [hlen]; exact hi)] at h2
    simpa using h2
  · intro h
    apply List.ext_getElem
    · rw [hlen, hlen]
    · intro j h1 h2
      rw [hget v j h1, hget w j h2]
      exact h _ (by rw [hlen] at h1; exact h1)

private lemma bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

lemma prefLen_le_of_prefixKey_subset (n s : ℕ) (x y : DyckWordN n) (hs : s ≤ n)
    (hs1 : 1 ≤ s) (hk : prefixKey n s x ⊆ prefixKey n s y) :
    prefLen n s x.1 ≤ prefLen n s y.1 := by
  have hLx2n := prefLen_le_length n s x hs
  have hx1 : 0 < prefLen n s x.1 := prefLen_pos n s x hs hs1
  have hlt : prefLen n s x.1 - 1 < 2 * n := by omega
  have htrue : x.1 ⟨prefLen n s x.1 - 1, hlt⟩ = true :=
    prefLen_sub_one_true n s x hs ⟨prefLen n s x.1 - 1, hlt⟩
      (by show prefLen n s x.1 - 1 + 1 = prefLen n s x.1; omega)
  have hmem : (⟨prefLen n s x.1 - 1, hlt⟩ : Fin (2 * n)) ∈ prefixKey n s x :=
    (mem_prefixKey_iff n s x hs _).mpr
      ⟨by show prefLen n s x.1 - 1 < prefLen n s x.1; omega, htrue⟩
  have hmem2 := (mem_prefixKey_iff n s y hs _).mp (hk hmem)
  have : prefLen n s x.1 - 1 < prefLen n s y.1 := hmem2.1
  omega

lemma prefLen_eq_of_prefixKey_eq (n s : ℕ) (x y : DyckWordN n) (hs : s ≤ n)
    (hk : prefixKey n s x = prefixKey n s y) :
    prefLen n s x.1 = prefLen n s y.1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp
  · exact le_antisymm
      (prefLen_le_of_prefixKey_subset n s x y hs hs1 (fun a ha => hk ▸ ha))
      (prefLen_le_of_prefixKey_subset n s y x hs hs1 (fun a ha => hk.symm ▸ ha))

/-- **Step 1: the prefix atom *is* the prefix.**  Two Dyck words have the same
`prefixKey n s` exactly when they agree on the initial segment ending at the
`s`-th up-step. -/
theorem prefixKey_eq_iff (n s : ℕ) (x y : DyckWordN n) (hs : s ≤ n) :
    prefixKey n s y = prefixKey n s x ↔
      (List.ofFn y.1).take (prefLen n s x.1)
        = (List.ofFn x.1).take (prefLen n s x.1) := by
  have hLx2n := prefLen_le_length n s x hs
  have hcx := upCount_prefLen n s x.1 (up_avail n s x hs)
  have hcy := upCount_prefLen n s y.1 (up_avail n s y hs)
  rw [take_ofFn_eq_iff n _ y.1 x.1 hLx2n]
  constructor
  · intro hk i hi
    have hLeq : prefLen n s y.1 = prefLen n s x.1 :=
      prefLen_eq_of_prefixKey_eq n s y x hs hk
    refine bool_eq_of_iff ?_
    constructor
    · intro h
      have hm : i ∈ prefixKey n s y :=
        (mem_prefixKey_iff n s y hs i).mpr ⟨by omega, h⟩
      rw [hk] at hm
      exact ((mem_prefixKey_iff n s x hs i).mp hm).2
    · intro h
      have hm : i ∈ prefixKey n s x := (mem_prefixKey_iff n s x hs i).mpr ⟨hi, h⟩
      rw [← hk] at hm
      exact ((mem_prefixKey_iff n s y hs i).mp hm).2
  · intro hpt
    have hLeq : prefLen n s y.1 = prefLen n s x.1 := by
      have hle1 : prefLen n s y.1 ≤ prefLen n s x.1 := by
        have hmem : prefLen n s x.1 ∈ {t : ℕ | s ≤ upCount n y.1 t} := by
          show s ≤ upCount n y.1 (prefLen n s x.1)
          rw [upCount_congr n y.1 x.1 (prefLen n s x.1) hpt]
          omega
        exact Nat.sInf_le hmem
      have hle2 : prefLen n s x.1 ≤ prefLen n s y.1 := by
        by_contra hcon
        push_neg at hcon
        have h1 := upCount_lt_of_lt_prefLen n s x.1 hcon
        have h3 := upCount_congr n y.1 x.1 (prefLen n s y.1)
          (fun i hi => hpt i (by omega))
        omega
      omega
    ext i
    rw [mem_prefixKey_iff n s y hs i, mem_prefixKey_iff n s x hs i, hLeq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hpt i h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hpt i h1]; exact h2⟩

/-! ## The revealed prefix, as a list -/

/-- The initial segment of `x` through its `s`-th up-step. -/
noncomputable def prefWord (n s : ℕ) (x : DyckWordN n) : List Bool :=
  (List.ofFn x.1).take (prefLen n s x.1)

lemma prefWord_length (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    (prefWord n s x).length = prefLen n s x.1 := by
  have := prefLen_le_length n s x hs
  rw [prefWord, List.length_take, List.length_ofFn]
  omega

lemma prefWord_count_true (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    (prefWord n s x).count true = s := by
  rw [prefWord, count_take_ofFn_bool]
  exact upCount_prefLen n s x.1 (up_avail n s x hs)

lemma prefWord_count_false (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    (prefWord n s x).count false = prefLen n s x.1 - s := by
  have h := count_true_add_count_false (prefWord n s x)
  rw [prefWord_length n s x hs, prefWord_count_true n s x hs] at h
  omega

lemma prefWord_nonNeg (n s : ℕ) (x : DyckWordN n) :
    nonNegFrom 0 (prefWord n s x) = true := by
  have hfull : nonNegFrom 0 (List.ofFn x.1) = true := ((isDyck_iff n x.1).mp x.2).2
  have h2 : nonNegFrom 0
      (prefWord n s x ++ (List.ofFn x.1).drop (prefLen n s x.1)) = true := by
    rw [prefWord, List.take_append_drop]; exact hfull
  rw [nonNegFrom_append] at h2
  exact h2.1

lemma prefWord_endHeight (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    endHeight 0 (prefWord n s x) = bdyHeight n s x.1 := by
  have h := endHeight_add_count (prefWord n s x) 0 (prefWord_nonNeg n s x)
  rw [prefWord_count_true n s x hs, prefWord_count_false n s x hs] at h
  have hle := prefLen_le_two_mul n s x hs
  have hge := le_prefLen n s x.1 (up_avail n s x hs)
  simp only [bdyHeight]
  omega

/-- **Step 1, counting form**: the `prefixKey`-fibre through `x` has exactly
`B_{n−s}(h)` elements, `h = bdyHeight n s x` being the height reached at the
end of the revealed prefix. -/
theorem keyCard_prefixKey (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    keyCard n (prefixKey n s) (prefixKey n s x)
      = ballot (n - s) (bdyHeight n s x.1) := by
  classical
  have hfil : (univ.filter fun y : DyckWordN n => prefixKey n s y = prefixKey n s x)
      = univ.filter fun y : DyckWordN n =>
          (List.ofFn y.1).take (prefWord n s x).length = prefWord n s x := by
    apply Finset.filter_congr
    intro y _
    rw [prefWord_length n s x hs, prefWord]
    exact prefixKey_eq_iff n s x y hs
  have hle := prefLen_le_two_mul n s x hs
  unfold keyCard
  rw [hfil, card_dyckWordN_prefix n (prefWord n s x) (prefWord_nonNeg n s x)
      (by rw [prefWord_count_true n s x hs]; exact hs)
      (by rw [prefWord_count_false n s x hs]; omega),
    prefWord_count_true n s x hs, prefWord_endHeight n s x hs]

/-! ## Step 2: the reverse–complement involution -/

private lemma bnot_eq_iff (a b : Bool) : ((!a) = b) ↔ (a = !b) := by
  cases a <;> cases b <;> simp

lemma rcWord_rcWord (n : ℕ) (w : Fin (2 * n) → Bool) : rcWord n (rcWord n w) = w := by
  funext i
  simp only [rcWord, Fin.rev_rev, Bool.not_not]

/-- Reversal matches an initial segment of `rcWord n w` with a final segment
of `w`, complemented. -/
lemma card_filter_rcWord (n k : ℕ) (w : Fin (2 * n) → Bool) (b : Bool) :
    (univ.filter fun i : Fin (2 * n) => (i : ℕ) < k ∧ rcWord n w i = b).card
      = (univ.filter fun j : Fin (2 * n) => 2 * n - k ≤ (j : ℕ) ∧ w j = !b).card := by
  refine Finset.card_equiv Fin.revPerm ?_
  intro i
  have hi := i.isLt
  have hbiff : (rcWord n w i = b) ↔ (w (Fin.rev i) = !b) := bnot_eq_iff _ _
  simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, hbiff.mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, hbiff.mpr h2⟩

lemma card_split (n t : ℕ) (w : Fin (2 * n) → Bool) (b : Bool) :
    (univ.filter fun j : Fin (2 * n) => (j : ℕ) < t ∧ w j = b).card
      + (univ.filter fun j : Fin (2 * n) => t ≤ (j : ℕ) ∧ w j = b).card
      = (univ.filter fun j : Fin (2 * n) => w j = b).card := by
  classical
  have hd : Disjoint (univ.filter fun j : Fin (2 * n) => (j : ℕ) < t ∧ w j = b)
      (univ.filter fun j : Fin (2 * n) => t ≤ (j : ℕ) ∧ w j = b) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [mem_filter, mem_univ, true_and] at hj hj'
    omega
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext j
  simp only [Finset.mem_union, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro h
    rcases Nat.lt_or_ge (j : ℕ) t with hj | hj
    · exact Or.inl ⟨hj, h⟩
    · exact Or.inr ⟨hj, h⟩

lemma filter_lt_two_mul (n : ℕ) (w : Fin (2 * n) → Bool) (b : Bool) :
    (univ.filter fun j : Fin (2 * n) => (j : ℕ) < 2 * n ∧ w j = b)
      = univ.filter fun j : Fin (2 * n) => w j = b := by
  apply Finset.filter_congr
  intro j _
  simp [j.isLt]

/-- **The reversal identity for heights.** -/
lemma height_rcWord (n k : ℕ) (w : Fin (2 * n) → Bool) :
    height n (rcWord n w) k = height n w (2 * n - k) - height n w (2 * n) := by
  have h1 := card_split n (2 * n - k) w false
  have h2 := card_split n (2 * n - k) w true
  simp only [height, card_filter_rcWord n k w true, card_filter_rcWord n k w false,
    Bool.not_true, Bool.not_false, filter_lt_two_mul]
  omega

theorem rcWord_isDyck (n : ℕ) (w : Fin (2 * n) → Bool) (hw : IsDyck n w) :
    IsDyck n (rcWord n w) := by
  have hzero : height n w 0 = 0 := by simp [height]
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [height_rcWord]
    have ha := hw.1 (2 * n - k) (by omega)
    have hb := hw.2
    omega
  · rw [height_rcWord, show 2 * n - 2 * n = 0 from by omega, hzero, hw.2]
    ring

/-- The reverse–complement involution on `DyckWordN n`. -/
def rcDyck (n : ℕ) (x : DyckWordN n) : DyckWordN n :=
  ⟨rcWord n x.1, rcWord_isDyck n x.1 x.2⟩

lemma rcDyck_rcDyck (n : ℕ) (x : DyckWordN n) : rcDyck n (rcDyck n x) = x :=
  Subtype.ext (rcWord_rcWord n x.1)

lemma rcDyck_involutive (n : ℕ) : Function.Involutive (rcDyck n) := rcDyck_rcDyck n

lemma rcDyck_bijective (n : ℕ) : Function.Bijective (rcDyck n) :=
  (rcDyck_involutive n).bijective

/-- **The suffix atom is the prefix atom of the reverse complement.** -/
lemma suffixKey_eq_prefixKey_rcDyck (n s : ℕ) (x : DyckWordN n) :
    suffixKey n s x = prefixKey n s (rcDyck n x) := rfl

/-- **Step 2, counting form**: the `suffixKey`-fibre through `x` is the
`prefixKey`-fibre through the reverse complement, transported by the
involution, hence has `B_{n−s}(k)` elements with `k` the boundary height read
from the right. -/
theorem keyCard_suffixKey (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    keyCard n (suffixKey n s) (suffixKey n s x)
      = ballot (n - s) (bdyHeight n s (rcWord n x.1)) := by
  classical
  have hbij : keyCard n (suffixKey n s) (suffixKey n s x)
      = keyCard n (prefixKey n s) (prefixKey n s (rcDyck n x)) := by
    unfold keyCard
    refine Finset.card_equiv ((rcDyck_involutive n).toPerm (rcDyck n)) ?_
    intro y
    simp only [mem_filter, mem_univ, true_and, Function.Involutive.coe_toPerm]
    rw [suffixKey_eq_prefixKey_rcDyck, suffixKey_eq_prefixKey_rcDyck]
  have h2 : (rcDyck n x).1 = rcWord n x.1 := rfl
  rw [hbij, keyCard_prefixKey n s (rcDyck n x) hs, h2]

/-! ## Step 3 groundwork: final segments -/

lemma drop_ofFn_eq_iff (n t : ℕ) (v w : Fin (2 * n) → Bool) :
    (List.ofFn v).drop t = (List.ofFn w).drop t ↔
      ∀ i : Fin (2 * n), t ≤ (i : ℕ) → v i = w i := by
  have hlen : ∀ u : Fin (2 * n) → Bool, ((List.ofFn u).drop t).length = 2 * n - t := by
    intro u; rw [List.length_drop, List.length_ofFn]
  have hget : ∀ (u : Fin (2 * n) → Bool) (j : ℕ) (hj : j < ((List.ofFn u).drop t).length)
      (i : Fin (2 * n)), (i : ℕ) = t + j → ((List.ofFn u).drop t)[j] = u i := by
    intro u j hj i hi
    rw [List.getElem_drop, List.getElem_ofFn]
    congr 1
    exact Fin.ext (by show t + j = (i : ℕ); omega)
  constructor
  · intro h i hi
    have hi2 := i.isLt
    have h1 : (i : ℕ) - t < ((List.ofFn v).drop t).length := by rw [hlen]; omega
    have h1' : (i : ℕ) - t < ((List.ofFn w).drop t).length := by rw [hlen]; omega
    have h2 := List.getElem_of_eq h h1
    rw [hget v _ h1 i (by omega), hget w _ h1' i (by omega)] at h2
    exact h2
  · intro h
    apply List.ext_getElem
    · rw [hlen, hlen]
    · intro j h1 h2
      have hj1 : t + j < 2 * n := by rw [hlen] at h1; omega
      rw [hget v j h1 ⟨t + j, hj1⟩ rfl, hget w j h2 ⟨t + j, hj1⟩ rfl]
      exact h _ (by show t ≤ t + j; omega)

lemma count_drop_ofFn_bool (n t : ℕ) (w : Fin (2 * n) → Bool) (b : Bool) :
    ((List.ofFn w).drop t).count b
      = (univ.filter fun j : Fin (2 * n) => t ≤ (j : ℕ) ∧ w j = b).card := by
  have hall : (List.ofFn w).count b
      = (univ.filter fun j : Fin (2 * n) => w j = b).card := by
    have h := count_take_ofFn_bool w b (2 * n)
    rw [List.take_of_length_le (by rw [List.length_ofFn])] at h
    rw [h, filter_lt_two_mul]
  have hsplit := card_split n t w b
  have hcat : ((List.ofFn w).take t).count b + ((List.ofFn w).drop t).count b
      = (List.ofFn w).count b := by
    rw [← List.count_append, List.take_append_drop]
  rw [count_take_ofFn_bool] at hcat
  omega

private lemma bnot_inj {a b : Bool} (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- **The suffix atom *is* the final segment.**  Two Dyck words have the same
`suffixKey n s` exactly when they agree on the terminal segment beginning at
the `s`-th up-step counted from the right. -/
theorem suffixKey_eq_iff (n s : ℕ) (x y : DyckWordN n) (hs : s ≤ n) :
    suffixKey n s y = suffixKey n s x ↔
      (List.ofFn y.1).drop (2 * n - prefLen n s (rcWord n x.1))
        = (List.ofFn x.1).drop (2 * n - prefLen n s (rcWord n x.1)) := by
  have hrx : (rcDyck n x).1 = rcWord n x.1 := rfl
  have hry : (rcDyck n y).1 = rcWord n y.1 := rfl
  have hL' : prefLen n s (rcWord n x.1) ≤ 2 * n :=
    prefLen_le_length n s (rcDyck n x) hs
  rw [suffixKey_eq_prefixKey_rcDyck, suffixKey_eq_prefixKey_rcDyck,
    prefixKey_eq_iff n s (rcDyck n x) (rcDyck n y) hs, hrx, hry,
    take_ofFn_eq_iff n _ _ _ hL', drop_ofFn_eq_iff]
  constructor
  · intro h j hj
    have hj2 := j.isLt
    have hb := h (Fin.rev j) (by rw [Fin.val_rev]; omega)
    have hb2 : (!(y.1 (Fin.rev (Fin.rev j)))) = (!(x.1 (Fin.rev (Fin.rev j)))) := hb
    rw [Fin.rev_rev] at hb2
    exact bnot_inj hb2
  · intro h i hi
    have hi2 := i.isLt
    have hb := h (Fin.rev i) (by rw [Fin.val_rev]; omega)
    show (!(y.1 (Fin.rev i))) = (!(x.1 (Fin.rev i)))
    rw [hb]

/-! ## The revealed suffix, as a list -/

/-- The terminal segment of `x` beginning at the `s`-th down-step counted from
the right, i.e. at the position of the `s`-th up-step of `rcWord n x.1`. -/
noncomputable def sufWord (n s : ℕ) (x : DyckWordN n) : List Bool :=
  (List.ofFn x.1).drop (2 * n - prefLen n s (rcWord n x.1))

lemma sufLen_le (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    prefLen n s (rcWord n x.1) ≤ 2 * n := prefLen_le_length n s (rcDyck n x) hs

lemma sufLen_le_two_mul (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    prefLen n s (rcWord n x.1) ≤ 2 * s := prefLen_le_two_mul n s (rcDyck n x) hs

lemma le_sufLen (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    s ≤ prefLen n s (rcWord n x.1) :=
  le_prefLen n s (rcDyck n x).1 (up_avail n s (rcDyck n x) hs)

lemma sufWord_length (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    (sufWord n s x).length = prefLen n s (rcWord n x.1) := by
  have hL' := sufLen_le n s x hs
  rw [sufWord, List.length_drop, List.length_ofFn]
  omega

lemma sufWord_count_false (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    (sufWord n s x).count false = s := by
  have h := card_filter_rcWord n (prefLen n s (rcWord n x.1)) x.1 true
  rw [Bool.not_true] at h
  rw [sufWord, count_drop_ofFn_bool, ← h]
  exact upCount_prefLen n s (rcWord n x.1) (up_avail n s (rcDyck n x) hs)

lemma sufWord_count_true (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    (sufWord n s x).count true = prefLen n s (rcWord n x.1) - s := by
  have h := count_true_add_count_false (sufWord n s x)
  rw [sufWord_length n s x hs, sufWord_count_false n s x hs] at h
  omega

lemma ofFn_count_true (n : ℕ) (x : DyckWordN n) : (List.ofFn x.1).count true = n :=
  ((isDyck_iff n x.1).mp x.2).1

lemma ofFn_count_false (n : ℕ) (x : DyckWordN n) : (List.ofFn x.1).count false = n := by
  have h := count_true_add_count_false (List.ofFn x.1)
  rw [ofFn_count_true, List.length_ofFn] at h
  omega

lemma sufWord_count_append (n s : ℕ) (x : DyckWordN n) (b : Bool) :
    ((List.ofFn x.1).take (2 * n - prefLen n s (rcWord n x.1))).count b
        + (sufWord n s x).count b
      = (List.ofFn x.1).count b := by
  rw [sufWord, ← List.count_append, List.take_append_drop]

/-- The revealed suffix is a nonnegative path started at the right-hand
boundary height. -/
lemma sufWord_nonNeg (n s : ℕ) (x : DyckWordN n) (hs : s ≤ n) :
    nonNegFrom (bdyHeight n s (rcWord n x.1)) (sufWord n s x) = true := by
  have hle := sufLen_le_two_mul n s x hs
  have hge := le_sufLen n s x hs
  have hfull : nonNegFrom 0 (List.ofFn x.1) = true := ((isDyck_iff n x.1).mp x.2).2
  have hsplit : nonNegFrom 0
      ((List.ofFn x.1).take (2 * n - prefLen n s (rcWord n x.1))
        ++ sufWord n s x) = true := by
    rw [sufWord, List.take_append_drop]; exact hfull
  rw [nonNegFrom_append] at hsplit
  have hT := endHeight_add_count _ 0 hsplit.1
  have hct := sufWord_count_append n s x true
  have hcf := sufWord_count_append n s x false
  rw [ofFn_count_true, sufWord_count_true n s x hs] at hct
  rw [ofFn_count_false, sufWord_count_false n s x hs] at hcf
  have hend : endHeight 0 ((List.ofFn x.1).take (2 * n - prefLen n s (rcWord n x.1)))
      = bdyHeight n s (rcWord n x.1) := by
    simp only [bdyHeight]
    omega
  rw [← hend]
  exact hsplit.2

/-! ## Step 3: the joint fibre -/

/-- **The joint atom fibre is a bridge count.**  Fixing both the prefix atom
and the suffix atom at level `s` leaves exactly `G_N(h,k)` Dyck words, where
`N = n − 2s` and `h`, `k` are the two boundary heights. -/
theorem keyCard_joint (n s : ℕ) (x : DyckWordN n) (h2s : 2 * s ≤ n) :
    keyCard n (fun y => (prefixKey n s y, suffixKey n s y))
        (prefixKey n s x, suffixKey n s x)
      = bridge (n - 2 * s) (bdyHeight n s x.1) (bdyHeight n s (rcWord n x.1)) := by
  have hs : s ≤ n := by omega
  have hLle := prefLen_le_two_mul n s x hs
  have hLge := le_prefLen n s x.1 (up_avail n s x hs)
  have hL'le := sufLen_le_two_mul n s x hs
  have hL'ge := le_sufLen n s x hs
  have hPlen := prefWord_length n s x hs
  have hPt := prefWord_count_true n s x hs
  have hPf := prefWord_count_false n s x hs
  have hSt := sufWord_count_true n s x hs
  have hSf := sufWord_count_false n s x hs
  have hh : bdyHeight n s x.1 = 2 * s - prefLen n s x.1 := rfl
  have hk : bdyHeight n s (rcWord n x.1) = 2 * s - prefLen n s (rcWord n x.1) := rfl
  have hidx : (prefWord n s x).length
      + ((n - 2 * s) + bdyHeight n s (rcWord n x.1)
        + ((n - 2 * s) + bdyHeight n s x.1))
      = 2 * n - prefLen n s (rcWord n x.1) := by
    rw [hPlen, hh, hk]; omega
  have hfil : (univ.filter fun y : DyckWordN n =>
        (prefixKey n s y, suffixKey n s y) = (prefixKey n s x, suffixKey n s x))
      = univ.filter fun y : DyckWordN n =>
          (List.ofFn y.1).take (prefWord n s x).length = prefWord n s x ∧
          (List.ofFn y.1).drop ((prefWord n s x).length
            + ((n - 2 * s) + bdyHeight n s (rcWord n x.1)
              + ((n - 2 * s) + bdyHeight n s x.1))) = sufWord n s x := by
    apply Finset.filter_congr
    intro y _
    rw [Prod.mk.injEq, hidx, hPlen, prefixKey_eq_iff n s x y hs,
      suffixKey_eq_iff n s x y hs]
    rfl
  have hkc : keyCard n (fun y => (prefixKey n s y, suffixKey n s y))
      (prefixKey n s x, suffixKey n s x)
      = (univ.filter fun y : DyckWordN n =>
          (prefixKey n s y, suffixKey n s y) = (prefixKey n s x, suffixKey n s x)).card :=
    rfl
  rw [hkc, hfil, card_dyckWordN_prefix_suffix n (prefWord n s x) (sufWord n s x)
      (n - 2 * s) (bdyHeight n s x.1) (bdyHeight n s (rcWord n x.1))
      (prefWord_nonNeg n s x) (prefWord_endHeight n s x hs) (sufWord_nonNeg n s x hs)
      (by rw [hPt, hSt, hk]; omega) (by rw [hPf, hSf, hh]; omega)]

/-! ## Step 4: the correlation ratio of the two atoms -/

/-- The stationary correlation ratio, written multiplicatively. -/
lemma Rratio_eq_nat (n q N h k : ℕ) :
    (Correlation.Rratio n q N h k : ℚ)
      = ((catalan n : ℚ) * (bridge N h k : ℚ))
        / ((ballot q h : ℚ) * (ballot q k : ℚ)) := by
  have h1 : (catalan n : ℚ) ≠ 0 := by
    have := Correlation.catalan_pos' n
    positivity
  have h2 : (ballot q h : ℚ) ≠ 0 := by
    have : 0 < ballot q h := Correlation.ballot_pos q h
    positivity
  have h3 : (ballot q k : ℚ) ≠ 0 := by
    have : 0 < ballot q k := Correlation.ballot_pos q k
    positivity
  simp only [Correlation.Rratio, Correlation.piXY, Correlation.piX]
  field_simp

/-- **Step 4**: the `logCorr` of the paper's two atoms *is* the logarithm of
the counting-side ratio `Rratio` at the parameters `q = n − s`, `N = n − 2s`,
`h`, `k` the two boundary heights. -/
theorem logCorr_eq_log_Rratio (n s : ℕ) (x : DyckWordN n) (h2s : 2 * s ≤ n) :
    logCorr n (prefixKey n s) (suffixKey n s) x
      = Real.log ((Correlation.Rratio n (n - s) (n - 2 * s)
          (bdyHeight n s x.1) (bdyHeight n s (rcWord n x.1)) : ℚ) : ℝ) := by
  have hs : s ≤ n := by omega
  rw [logCorr, keyCard_prefixKey n s x hs, keyCard_suffixKey n s x hs,
    keyCard_joint n s x h2s, card_dyckWordN, Rratio_eq_nat]
  congr 1
  push_cast
  ring

/-- **Paper eq. `eq:Rfinal` for the two atoms**, in exactly the shape the hypothesis
`hR` of `TwoEnded.twoEnded_entropy_bound_of` asks for. -/
theorem logCorr_le (n s : ℕ) (x : DyckWordN n) (hn1 : 1 ≤ n) (h8 : 8 * s ≤ n) :
    logCorr n (prefixKey n s) (suffixKey n s) x
      ≤ 3 * Real.log (Real.exp 1 * (n : ℝ))
        + (((bdyHeight n s x.1 : ℝ) ^ 2 / (n : ℝ))
           + ((bdyHeight n s (rcWord n x.1) : ℝ) ^ 2 / (n : ℝ))) / 3 := by
  have h2s : 2 * s ≤ n := by omega
  have hbound := Correlation.log_Rratio_le n (n - 2 * s) s
    (bdyHeight n s x.1) (bdyHeight n s (rcWord n x.1)) (by omega) (by omega) hn1
  rw [show n - 2 * s + s = n - s from by omega] at hbound
  have harith : ∀ a b : ℝ,
      (a + b) / (3 * (n : ℝ)) = (a / (n : ℝ) + b / (n : ℝ)) / 3 := by
    intro a b; ring
  rw [logCorr_eq_log_Rratio n s x h2s, ← harith]
  exact hbound

/-! ## Measurability of the boundary heights -/

lemma bdyHeight_congr_prefixKey (n s : ℕ) (x y : DyckWordN n) (hs : s ≤ n)
    (h : prefixKey n s x = prefixKey n s y) :
    bdyHeight n s x.1 = bdyHeight n s y.1 := by
  simp only [bdyHeight, prefLen_eq_of_prefixKey_eq n s x y hs h]

lemma bdyHeight_congr_suffixKey (n s : ℕ) (x y : DyckWordN n) (hs : s ≤ n)
    (h : suffixKey n s x = suffixKey n s y) :
    bdyHeight n s (rcWord n x.1) = bdyHeight n s (rcWord n y.1) := by
  have h2 : prefixKey n s (rcDyck n x) = prefixKey n s (rcDyck n y) := h
  have h3 : prefLen n s (rcWord n x.1) = prefLen n s (rcWord n y.1) :=
    prefLen_eq_of_prefixKey_eq n s (rcDyck n x) (rcDyck n y) hs h2
  simp only [bdyHeight, h3]

lemma sum_rcDyck (n : ℕ) (g : DyckWordN n → ℝ) :
    ∑ x : DyckWordN n, g (rcDyck n x) = ∑ x : DyckWordN n, g x :=
  Fintype.sum_bijective (rcDyck n) (rcDyck_bijective n) _ _ (fun _ => rfl)

/-- The right-hand exponential moment equals the left-hand one, by the
reverse–complement involution. -/
lemma avgOn_exp_bdyHeight_rc (n s : ℕ) :
    avgOn n univ (fun x : DyckWordN n =>
        Real.exp ((bdyHeight n s (rcWord n x.1) : ℝ) ^ 2 / n))
      = bdyExpMoment n s := by
  simp only [avgOn, bdyExpMoment, Finset.card_univ]
  congr 1
  exact sum_rcDyck n (fun x => Real.exp ((bdyHeight n s x.1 : ℝ) ^ 2 / n))

end Marginals

/-! ## Step 5: the two-ended entropy bound -/

open Finset TwoEnded Marginals in
/-- **Two-ended entropy bound** (Lemma `lem:twoended`, eq. `eq:goal`): with `m = ⌊n/8⌋`,
`H_X + H_Y ≤ (3/2)·H(f) + C·log(en)`. -/
theorem twoEnded_entropy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 16 ≤ n → ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      ent n (condAvg n (prefixKey n (n / 8)) f) +
        ent n (condAvg n (suffixKey n (n / 8)) f) ≤
      3 / 2 * ent n f + C * Real.log (Real.exp 1 * n) := by
  refine ⟨25 / 2, by norm_num, ?_⟩
  intro n hn f hf hnorm
  set m := n / 8 with hmdef
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have h8 : 8 * m ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hφ : ∀ x y : DyckWordN n, prefixKey n m x = prefixKey n m y →
      ((bdyHeight n m x.1 : ℝ) ^ 2 / n) = ((bdyHeight n m y.1 : ℝ) ^ 2 / n) := by
    intro x y h
    rw [bdyHeight_congr_prefixKey n m x y hmn h]
  have hψ : ∀ x y : DyckWordN n, suffixKey n m x = suffixKey n m y →
      ((bdyHeight n m (rcWord n x.1) : ℝ) ^ 2 / n)
        = ((bdyHeight n m (rcWord n y.1) : ℝ) ^ 2 / n) := by
    intro x y h
    rw [bdyHeight_congr_suffixKey n m x y hmn h]
  have hBx : Real.log (avgOn n univ (fun x : DyckWordN n =>
      Real.exp ((bdyHeight n m x.1 : ℝ) ^ 2 / n)))
        ≤ 8 * Real.log (Real.exp 1 * n) := by
    rw [avgOn_exp_bdyHeight]
    exact log_bdyExpMoment_le n m hn1 hm1 h8
  have hBy : Real.log (avgOn n univ (fun x : DyckWordN n =>
      Real.exp ((bdyHeight n m (rcWord n x.1) : ℝ) ^ 2 / n)))
        ≤ 8 * Real.log (Real.exp 1 * n) := by
    rw [avgOn_exp_bdyHeight_rc]
    exact log_bdyExpMoment_le n m hn1 hm1 h8
  have key := twoEnded_entropy_bound_of n (prefixKey n m) (suffixKey n m) f
    (fun x => ((bdyHeight n m x.1 : ℝ) ^ 2 / n))
    (fun x => ((bdyHeight n m (rcWord n x.1) : ℝ) ^ 2 / n))
    hf hnorm hφ hψ (3 * Real.log (Real.exp 1 * n)) (8 * Real.log (Real.exp 1 * n))
    (8 * Real.log (Real.exp 1 * n))
    (fun x => logCorr_le n m x hn1 h8) hBx hBy
  linarith [key]

end DyckCert
