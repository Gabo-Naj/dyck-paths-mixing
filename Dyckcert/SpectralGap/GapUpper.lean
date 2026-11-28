/-
Upper bound on the spectral gap: `gap(L_n) ≤ 2n + 2`.

The proof builds a block involution, a `±1` test function and two neighbour-counting
lemmas on top of `Adj` (`Setup/Toolkit.lean`), `Raising` and `Drift`.
-/
import Dyckcert.Setup.Toolkit
namespace DyckCert

open Finset

section Helpers

variable {n : ℕ}

/-! ## The two block positions -/

/-- First block position (0-indexed `1`). -/
def bpos1 (hn : 2 ≤ n) : Fin (2 * n) := ⟨1, by omega⟩

/-- Second block position (0-indexed `2`). -/
def bpos2 (hn : 2 ≤ n) : Fin (2 * n) := ⟨2, by omega⟩

lemma bpos1_lt_bpos2 (hn : 2 ≤ n) : bpos1 hn < bpos2 hn := by
  simp [bpos1, bpos2, Fin.lt_def]

lemma bpos1_ne_bpos2 (hn : 2 ≤ n) : bpos1 hn ≠ bpos2 hn :=
  ne_of_lt (bpos1_lt_bpos2 hn)

/-! ## Height recurrence -/

/-- Reading one more letter changes the height by `±1`. -/
lemma height_succ (n : ℕ) (w : Fin (2 * n) → Bool) (k : ℕ) (hk : k < 2 * n) :
    height n w (k + 1) = height n w k + (if w ⟨k, hk⟩ then (1 : ℤ) else -1) := by
  have key : ∀ m : Fin (2 * n),
      (if (m : ℕ) < k + 1 then (if w m then (1 : ℤ) else -1) else 0)
        = (if (m : ℕ) < k then (if w m then (1 : ℤ) else -1) else 0)
          + (if m = (⟨k, hk⟩ : Fin (2 * n)) then (if w m then (1 : ℤ) else -1) else 0) := by
    intro m
    by_cases hm : m = (⟨k, hk⟩ : Fin (2 * n))
    · subst hm; simp
    · have hv : (m : ℕ) ≠ k := fun h => hm (Fin.ext h)
      by_cases h1 : (m : ℕ) < k
      · have h2 : (m : ℕ) < k + 1 := Nat.lt_succ_of_lt h1
        simp [h1, h2, hm]
      · have h2 : ¬ ((m : ℕ) < k + 1) := by omega
        simp [h1, h2, hm]
  rw [height_eq_sum, height_eq_sum, Finset.sum_congr rfl (fun m _ => key m),
    Finset.sum_add_distrib, Finset.sum_ite_eq' univ (⟨k, hk⟩ : Fin (2 * n))]
  simp

lemma height_zero (n : ℕ) (w : Fin (2 * n) → Bool) : height n w 0 = 0 := by
  simp [height]

/-- A Dyck word starts with an up-step (`height 1 = ±1` and `≥ 0`). -/
lemma dyck_zero_true (n : ℕ) (w : Fin (2 * n) → Bool) (hw : IsDyck n w)
    (h0 : 0 < 2 * n) : w ⟨0, h0⟩ = true := by
  by_contra hb
  have hb' : w ⟨0, h0⟩ = false := by
    cases h : w ⟨0, h0⟩
    · rfl
    · exact absurd h hb
  have h1 := height_succ n w 0 h0
  rw [height_zero, zero_add, hb'] at h1
  have h2 := hw.1 (0 + 1) (by omega)
  rw [h1] at h2
  norm_num at h2

/-- If a Dyck word carries an up-step at position `1`, its height at `2` is `2`. -/
lemma height_two_eq (n : ℕ) (w : Fin (2 * n) → Bool) (hw : IsDyck n w)
    (h2n : 2 ≤ 2 * n) (hb : w ⟨1, by omega⟩ = true) : height n w 2 = 2 := by
  have h0 : 0 < 2 * n := by omega
  have hA := height_succ n w 0 h0
  rw [height_zero, zero_add, dyck_zero_true n w hw h0] at hA
  have hB := height_succ n w 1 (by omega)
  rw [hb] at hB
  norm_num at hA hB
  omega

/-- `swapWord` is symmetric in its two positions. -/
lemma swapWord_comm (n : ℕ) (w : Fin (2 * n) → Bool) (i j : Fin (2 * n)) :
    swapWord n w i j = swapWord n w j i := by
  simp [swapWord, Equiv.swap_comm]

/-- Height identity for the (lowering) block swap. -/
lemma height_blockSwap (hn : 2 ≤ n) (w : Fin (2 * n) → Bool)
    (h1 : w (bpos1 hn) = true) (h2 : w (bpos2 hn) = false) (k : ℕ) :
    height n (swapWord n w (bpos1 hn) (bpos2 hn)) k
      = height n w k + 2 * ((if 2 < k then (1 : ℤ) else 0) - (if 1 < k then (1 : ℤ) else 0)) := by
  rw [swapWord_comm]
  exact height_swapWord n w (bpos2 hn) (bpos1 hn) (bpos1_ne_bpos2 hn).symm h2 h1 k

/-- **Block swap preserves the Dyck property.** -/
lemma isDyck_blockSwap (hn : 2 ≤ n) (w : Fin (2 * n) → Bool) (hw : IsDyck n w) :
    IsDyck n (swapWord n w (bpos1 hn) (bpos2 hn)) := by
  cases h1 : w (bpos1 hn) <;> cases h2 : w (bpos2 hn)
  · rw [swapWord_eq_of_eq w _ _ (by rw [h1, h2])]; exact hw
  · exact isDyck_swap_of_lt w hw _ _ (bpos1_lt_bpos2 hn) h1 h2
  · -- the lowering case: height drops by `2` only at `k = 2`, where it is `2`.
    have hb : w ⟨1, by omega⟩ = true := h1
    have hh2 : height n w 2 = 2 := height_two_eq n w hw (by omega) hb
    constructor
    · intro k hk
      rw [height_blockSwap hn w h1 h2 k]
      have hbk := hw.1 k hk
      by_cases hk2 : 2 < k
      · have hk1 : 1 < k := by omega
        simp only [hk1, hk2, if_true]
        linarith
      · by_cases hk1 : 1 < k
        · have hkeq : k = 2 := by omega
          subst hkeq
          simp only [hk2, hk1, if_true, if_false]
          norm_num
          linarith
        · simp only [hk1, hk2, if_false]
          norm_num
          linarith
    · rw [height_blockSwap hn w h1 h2 (2 * n)]
      have ha : (2 : ℕ) < 2 * n := by omega
      have hb2 : (1 : ℕ) < 2 * n := by omega
      simp only [ha, hb2, if_true]
      have := hw.2
      linarith
  · rw [swapWord_eq_of_eq w _ _ (by rw [h1, h2])]; exact hw

/-! ## The block involution on states -/

lemma swapWord_swapWord (n : ℕ) (w : Fin (2 * n) → Bool) (i j : Fin (2 * n)) :
    swapWord n (swapWord n w i j) i j = w := by
  funext m
  simp [swapWord, Function.comp_apply]

/-- The involution of `DyckWordN n` that transposes the two block letters. -/
def blockSwap (hn : 2 ≤ n) (x : DyckWordN n) : DyckWordN n :=
  ⟨swapWord n x.1 (bpos1 hn) (bpos2 hn), isDyck_blockSwap hn x.1 x.2⟩

lemma blockSwap_eq_step (hn : 2 ≤ n) (x : DyckWordN n) :
    blockSwap hn x = step n x (bpos1 hn) (bpos2 hn) :=
  (step_eq_of_legal x _ _ (isDyck_blockSwap hn x.1 x.2)).symm

lemma blockSwap_involutive (hn : 2 ≤ n) : Function.Involutive (blockSwap (n := n) hn) := by
  intro x
  exact Subtype.ext (swapWord_swapWord n x.1 _ _)

lemma blockSwap_bpos1 (hn : 2 ≤ n) (x : DyckWordN n) :
    (blockSwap hn x).1 (bpos1 hn) = x.1 (bpos2 hn) := by
  simp [blockSwap, swapWord, Function.comp_apply]

lemma blockSwap_bpos2 (hn : 2 ≤ n) (x : DyckWordN n) :
    (blockSwap hn x).1 (bpos2 hn) = x.1 (bpos1 hn) := by
  simp [blockSwap, swapWord, Function.comp_apply]

/-! ## Symmetry of adjacency -/

/-- An adjacent state is literally the transposed word (the move was legal). -/
lemma adj_swapWord {x y : DyckWordN n} (h : Adj n x y) :
    ∃ i j : Fin (2 * n), i < j ∧ y.1 = swapWord n x.1 i j := by
  obtain ⟨hne, i, j, hij, hstep⟩ := h
  refine ⟨i, j, hij, ?_⟩
  by_cases hd : IsDyck n (swapWord n x.1 i j)
  · rw [step_eq_of_legal x i j hd] at hstep
    rw [← hstep]
  · rw [step_eq_of_illegal x i j hd] at hstep
    exact absurd hstep hne

/-- Adjacency is symmetric: a transposition is its own inverse. -/
lemma adj_symm {x y : DyckWordN n} (h : Adj n x y) : Adj n y x := by
  obtain ⟨i, j, hij, hy⟩ := adj_swapWord h
  have hback : swapWord n y.1 i j = x.1 := by rw [hy, swapWord_swapWord]
  refine ⟨h.1.symm, i, j, hij, ?_⟩
  rw [step_eq_of_legal y i j (by rw [hback]; exact x.2)]
  exact Subtype.ext hback

/-! ## The `±1` test function on the block -/

/-- Test function: `+1` on `UD` blocks, `−1` on `DU` blocks, `0` otherwise. -/
noncomputable def tf (hn : 2 ≤ n) (x : DyckWordN n) : ℝ :=
  if x.1 (bpos1 hn) = true ∧ x.1 (bpos2 hn) = false then 1
  else if x.1 (bpos1 hn) = false ∧ x.1 (bpos2 hn) = true then -1 else 0

lemma tf_eq_zero_of_eq (hn : 2 ≤ n) {x : DyckWordN n}
    (h : x.1 (bpos1 hn) = x.1 (bpos2 hn)) : tf hn x = 0 := by
  simp only [tf]
  cases h1 : x.1 (bpos1 hn) <;> rw [h1] at h <;> simp [h.symm]

lemma tf_sq (hn : 2 ≤ n) (x : DyckWordN n) :
    tf hn x ^ 2 = if x.1 (bpos1 hn) = x.1 (bpos2 hn) then 0 else 1 := by
  simp only [tf]
  cases h1 : x.1 (bpos1 hn) <;> cases h2 : x.1 (bpos2 hn) <;> norm_num

lemma tf_cases (hn : 2 ≤ n) (x : DyckWordN n) :
    tf hn x = 1 ∨ tf hn x = -1 ∨ tf hn x = 0 := by
  simp only [tf]
  cases h1 : x.1 (bpos1 hn) <;> cases h2 : x.1 (bpos2 hn) <;> norm_num

/-- On a mixed state the two block letters are determined by the sign. -/
lemma tf_eq_one_iff (hn : 2 ≤ n) (x : DyckWordN n) :
    tf hn x = 1 ↔ (x.1 (bpos1 hn) = true ∧ x.1 (bpos2 hn) = false) := by
  simp only [tf]
  cases h1 : x.1 (bpos1 hn) <;> cases h2 : x.1 (bpos2 hn) <;> norm_num

lemma tf_eq_neg_one_iff (hn : 2 ≤ n) (x : DyckWordN n) :
    tf hn x = -1 ↔ (x.1 (bpos1 hn) = false ∧ x.1 (bpos2 hn) = true) := by
  simp only [tf]
  cases h1 : x.1 (bpos1 hn) <;> cases h2 : x.1 (bpos2 hn) <;> norm_num

lemma tf_blockSwap (hn : 2 ≤ n) (x : DyckWordN n) :
    tf hn (blockSwap hn x) = - tf hn x := by
  simp only [tf, blockSwap_bpos1, blockSwap_bpos2]
  cases h1 : x.1 (bpos1 hn) <;> cases h2 : x.1 (bpos2 hn) <;> norm_num

/-- **The test function has mean zero.** -/
lemma sum_tf_eq_zero (hn : 2 ≤ n) : ∑ x : DyckWordN n, tf hn x = 0 := by
  have key : ∑ x : DyckWordN n, tf hn (blockSwap hn x) = ∑ x : DyckWordN n, tf hn x :=
    Fintype.sum_bijective (blockSwap hn) (blockSwap_involutive hn).bijective
      (fun x => tf hn (blockSwap hn x)) (tf hn) (fun _ => rfl)
  have h2 : ∑ x : DyckWordN n, tf hn (blockSwap hn x) = ∑ x : DyckWordN n, -tf hn x :=
    Finset.sum_congr rfl fun x _ => tf_blockSwap hn x
  rw [Finset.sum_neg_distrib] at h2
  linarith [key, h2]

/-! ## A mixed state exists: the alternating word `UDUD…` -/

/-- Heights of the alternating word are `k % 2`. -/
lemma alt_height (n k : ℕ) (hk : k ≤ 2 * n) :
    height n (fun i : Fin (2 * n) => decide ((i : ℕ) % 2 = 0)) k
      = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => simp [height_zero]
  | succ k ih =>
    have hk' : k < 2 * n := by omega
    have h := height_succ n (fun i : Fin (2 * n) => decide ((i : ℕ) % 2 = 0)) k hk'
    rw [ih (by omega)] at h
    rw [h]
    by_cases hp : k % 2 = 0
    · have h1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hp, h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [hp, h1]

/-- The alternating word is a Dyck word. -/
lemma alt_isDyck (n : ℕ) : IsDyck n (fun i : Fin (2 * n) => decide ((i : ℕ) % 2 = 0)) := by
  constructor
  · intro k hk
    rw [alt_height n k hk]
    split <;> norm_num
  · rw [alt_height n (2 * n) le_rfl]
    simp [Nat.mul_mod_right]

/-- **The test function is not identically zero.** -/
lemma exists_tf_ne_zero (hn : 2 ≤ n) : ∃ x : DyckWordN n, tf hn x ≠ 0 := by
  refine ⟨⟨fun i : Fin (2 * n) => decide ((i : ℕ) % 2 = 0), alt_isDyck n⟩, ?_⟩
  have h : tf hn ⟨fun i : Fin (2 * n) => decide ((i : ℕ) % 2 = 0), alt_isDyck n⟩ = -1 := by
    rw [tf_eq_neg_one_iff]
    constructor <;> simp [bpos1, bpos2]
  rw [h]
  norm_num

/-! ## Neighbour counting -/

lemma swapWord_apply_of_ne (n : ℕ) (w : Fin (2 * n) → Bool) (i j m : Fin (2 * n))
    (h1 : m ≠ i) (h2 : m ≠ j) : swapWord n w i j m = w m := by
  simp [swapWord, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- If an adjacent state differs from `x` at position `a`, then the move was the
transposition of `a` with some position `q` carrying the opposite letter. -/
lemma adj_eq_step_at {x y : DyckWordN n} (hxy : Adj n x y) (a : Fin (2 * n))
    (hdiff : y.1 a ≠ x.1 a) : ∃ q : Fin (2 * n), x.1 q ≠ x.1 a ∧ y = step n x a q := by
  obtain ⟨i, j, hij, hy⟩ := adj_swapWord hxy
  have ha : a = i ∨ a = j := by
    by_contra h
    push_neg at h
    exact hdiff (by rw [hy]; exact swapWord_apply_of_ne n x.1 i j a h.1 h.2)
  rcases ha with ha | ha
  · subst ha
    have hval : y.1 a = x.1 j := by
      rw [hy]; simp [swapWord, Equiv.swap_apply_left]
    refine ⟨j, by rw [← hval]; exact hdiff, ?_⟩
    have hleg : IsDyck n (swapWord n x.1 a j) := by rw [← hy]; exact y.2
    rw [step_eq_of_legal x a j hleg]
    exact Subtype.ext hy
  · subst ha
    have hy' : y.1 = swapWord n x.1 a i := by rw [hy, swapWord_comm]
    have hval : y.1 a = x.1 i := by
      rw [hy']; simp [swapWord, Equiv.swap_apply_left]
    refine ⟨i, by rw [← hval]; exact hdiff, ?_⟩
    have hleg : IsDyck n (swapWord n x.1 a i) := by rw [← hy']; exact y.2
    rw [step_eq_of_legal x a i hleg]
    exact Subtype.ext hy'

/-- A Dyck word has exactly `n` positions carrying the letter opposite to any
given position. -/
lemma card_opposite (n : ℕ) (w : Fin (2 * n) → Bool) (hw : IsDyck n w) (a : Fin (2 * n)) :
    (univ.filter fun q : Fin (2 * n) => w q ≠ w a).card = n := by
  have htrue := card_true_of_isDyck w hw
  have hsplit := card_filter_true_add_false (2 * n) w
  cases ha : w a
  · have he : (univ.filter fun q : Fin (2 * n) => w q ≠ false)
        = univ.filter fun q : Fin (2 * n) => w q = true := by
      ext q
      simp only [mem_filter, mem_univ, true_and]
      cases hq : w q <;> simp
    rw [he, htrue]
  · have he : (univ.filter fun q : Fin (2 * n) => w q ≠ true)
        = univ.filter fun q : Fin (2 * n) => w q = false := by
      ext q
      simp only [mem_filter, mem_univ, true_and]
      cases hq : w q <;> simp
    rw [he]
    omega

/-- **A mixed state has at most `2n` non-mixed neighbours.** -/
lemma card_nonmixed_nbrs (hn : 2 ≤ n) (x : DyckWordN n)
    (hx : x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)) :
    (univ.filter fun y : DyckWordN n =>
      Adj n x y ∧ y.1 (bpos1 hn) = y.1 (bpos2 hn)).card ≤ 2 * n := by
  have hsub : (univ.filter fun y : DyckWordN n =>
      Adj n x y ∧ y.1 (bpos1 hn) = y.1 (bpos2 hn)) ⊆
      ((univ.filter fun q : Fin (2 * n) => x.1 q ≠ x.1 (bpos1 hn)).image
        (fun q => step n x (bpos1 hn) q)) ∪
      ((univ.filter fun q : Fin (2 * n) => x.1 q ≠ x.1 (bpos2 hn)).image
        (fun q => step n x (bpos2 hn) q)) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨hadj, hyeq⟩ := hy
    have hone : y.1 (bpos1 hn) ≠ x.1 (bpos1 hn) ∨ y.1 (bpos2 hn) ≠ x.1 (bpos2 hn) := by
      by_contra hc
      push_neg at hc
      exact hx (by rw [← hc.1, ← hc.2, hyeq])
    rcases hone with h | h
    · obtain ⟨q, hq, hstep⟩ := adj_eq_step_at hadj (bpos1 hn) h
      exact mem_union_left _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hq⟩, hstep.symm⟩)
    · obtain ⟨q, hq, hstep⟩ := adj_eq_step_at hadj (bpos2 hn) h
      exact mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hq⟩, hstep.symm⟩)
  calc (univ.filter fun y : DyckWordN n =>
          Adj n x y ∧ y.1 (bpos1 hn) = y.1 (bpos2 hn)).card
      ≤ (((univ.filter fun q : Fin (2 * n) => x.1 q ≠ x.1 (bpos1 hn)).image
            (fun q => step n x (bpos1 hn) q)) ∪
          ((univ.filter fun q : Fin (2 * n) => x.1 q ≠ x.1 (bpos2 hn)).image
            (fun q => step n x (bpos2 hn) q))).card := Finset.card_le_card hsub
    _ ≤ ((univ.filter fun q : Fin (2 * n) => x.1 q ≠ x.1 (bpos1 hn)).image
            (fun q => step n x (bpos1 hn) q)).card
        + ((univ.filter fun q : Fin (2 * n) => x.1 q ≠ x.1 (bpos2 hn)).image
            (fun q => step n x (bpos2 hn) q)).card := Finset.card_union_le _ _
    _ ≤ (univ.filter fun q : Fin (2 * n) => x.1 q ≠ x.1 (bpos1 hn)).card
        + (univ.filter fun q : Fin (2 * n) => x.1 q ≠ x.1 (bpos2 hn)).card :=
          Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
    _ = n + n := by
          rw [card_opposite n x.1 x.2 (bpos1 hn), card_opposite n x.1 x.2 (bpos2 hn)]
    _ = 2 * n := by ring

lemma tf_eq_zero_iff (hn : 2 ≤ n) (x : DyckWordN n) :
    tf hn x = 0 ↔ x.1 (bpos1 hn) = x.1 (bpos2 hn) := by
  simp only [tf]
  cases h1 : x.1 (bpos1 hn) <;> cases h2 : x.1 (bpos2 hn) <;> norm_num

lemma tf_sq_eq_one (hn : 2 ≤ n) {x : DyckWordN n}
    (hx : x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)) : tf hn x ^ 2 = 1 := by
  rw [tf_sq, if_neg hx]

lemma tf_ne_zero (hn : 2 ≤ n) {x : DyckWordN n}
    (hx : x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)) : tf hn x ≠ 0 := by
  intro h
  exact hx ((tf_eq_zero_iff hn x).mp h)

/-- **The block-swap partner is the only neighbour with the opposite sign.** -/
lemma opp_nbr_unique (hn : 2 ≤ n) {x y : DyckWordN n} (hadj : Adj n x y)
    (hx : tf hn x ≠ 0) (hopp : tf hn y = - tf hn x) : y = blockSwap hn x := by
  -- both block letters must have changed
  have hd1 : y.1 (bpos1 hn) ≠ x.1 (bpos1 hn) ∧ y.1 (bpos2 hn) ≠ x.1 (bpos2 hn) := by
    rcases tf_cases hn x with hxv | hxv | hxv
    · have hyv : tf hn y = -1 := by rw [hopp, hxv]
      obtain ⟨ha, hb⟩ := (tf_eq_one_iff hn x).mp hxv
      obtain ⟨hc, hd⟩ := (tf_eq_neg_one_iff hn y).mp hyv
      exact ⟨by rw [ha, hc]; simp, by rw [hb, hd]; simp⟩
    · have hyv : tf hn y = 1 := by rw [hopp, hxv]; norm_num
      obtain ⟨ha, hb⟩ := (tf_eq_neg_one_iff hn x).mp hxv
      obtain ⟨hc, hd⟩ := (tf_eq_one_iff hn y).mp hyv
      exact ⟨by rw [ha, hc]; simp, by rw [hb, hd]; simp⟩
    · exact absurd hxv hx
  obtain ⟨i, j, hij, hy⟩ := adj_swapWord hadj
  have ha1 : bpos1 hn = i ∨ bpos1 hn = j := by
    by_contra h
    push_neg at h
    exact hd1.1 (by rw [hy]; exact swapWord_apply_of_ne n x.1 i j _ h.1 h.2)
  have ha2 : bpos2 hn = i ∨ bpos2 hn = j := by
    by_contra h
    push_neg at h
    exact hd1.2 (by rw [hy]; exact swapWord_apply_of_ne n x.1 i j _ h.1 h.2)
  rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
  · exact absurd (h1.trans h2.symm) (bpos1_ne_bpos2 hn)
  · refine Subtype.ext ?_
    show y.1 = swapWord n x.1 (bpos1 hn) (bpos2 hn)
    rw [h1, h2]; exact hy
  · exfalso
    have hlt : bpos2 hn < bpos1 hn := by rw [h1, h2]; exact hij
    exact absurd hlt (not_lt.mpr (le_of_lt (bpos1_lt_bpos2 hn)))
  · exact absurd (h1.trans h2.symm) (bpos1_ne_bpos2 hn)

/-! ## The Dirichlet bound at a mixed state -/

lemma sum_mem_boole (S : Finset (DyckWordN n)) :
    ∑ y : DyckWordN n, (if y ∈ S then (1 : ℝ) else 0) = S.card := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Row bound at a mixed state**: `2` for the block-swap partner plus `1/2`
for each of the at most `2n` non-mixed neighbours. -/
lemma tf_dirichlet_mixed (hn : 2 ≤ n) (x : DyckWordN n)
    (hx : x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)) :
    (∑ y : DyckWordN n, if Adj n x y then (tf hn x - tf hn y) ^ 2 / 2 else 0)
      ≤ 2 + (n : ℝ) := by
  classical
  set S1 : Finset (DyckWordN n) :=
    univ.filter (fun y => Adj n x y ∧ tf hn y = - tf hn x) with hS1
  set S2 : Finset (DyckWordN n) :=
    univ.filter (fun y => Adj n x y ∧ y.1 (bpos1 hn) = y.1 (bpos2 hn)) with hS2
  have hx0 : tf hn x ≠ 0 := tf_ne_zero hn hx
  have hxsq : tf hn x ^ 2 = 1 := tf_sq_eq_one hn hx
  have hcard1 : S1.card ≤ 1 := by
    have hsub : S1 ⊆ {blockSwap hn x} := by
      intro y hy
      rw [hS1, mem_filter] at hy
      rw [mem_singleton]
      exact opp_nbr_unique hn hy.2.1 hx0 hy.2.2
    simpa using Finset.card_le_card hsub
  have hcard2 : S2.card ≤ 2 * n := card_nonmixed_nbrs hn x hx
  have key : ∀ y : DyckWordN n,
      (if Adj n x y then (tf hn x - tf hn y) ^ 2 / 2 else 0)
        ≤ 2 * (if y ∈ S1 then (1 : ℝ) else 0) + (1 / 2) * (if y ∈ S2 then (1 : ℝ) else 0) := by
    intro y
    have hnn1 : (0 : ℝ) ≤ 2 * (if y ∈ S1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn2 : (0 : ℝ) ≤ (1 / 2) * (if y ∈ S2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    by_cases hadj : Adj n x y
    · by_cases hb : tf hn y = 0
      · have hyS2 : y ∈ S2 := by
          rw [hS2, mem_filter]
          exact ⟨mem_univ _, hadj, (tf_eq_zero_iff hn y).mp hb⟩
        rw [if_pos hadj, if_pos hyS2, hb, sub_zero, hxsq]
        linarith
      · by_cases hab : tf hn y = tf hn x
        · have hz : (tf hn x - tf hn y) ^ 2 / 2 = 0 := by rw [hab]; ring
          rw [if_pos hadj, hz]
          linarith
        · have hopp : tf hn y = - tf hn x := by
            rcases tf_cases hn x with h | h | h
            · rcases tf_cases hn y with h' | h' | h'
              · exact absurd (h'.trans h.symm) hab
              · rw [h, h']
              · exact absurd h' hb
            · rcases tf_cases hn y with h' | h' | h'
              · rw [h, h']; norm_num
              · exact absurd (h'.trans h.symm) hab
              · exact absurd h' hb
            · exact absurd h hx0
          have hyS1 : y ∈ S1 := by
            rw [hS1, mem_filter]
            exact ⟨mem_univ _, hadj, hopp⟩
          have hval : (tf hn x - tf hn y) ^ 2 / 2 = 2 * tf hn x ^ 2 := by rw [hopp]; ring
          rw [if_pos hadj, hval, hxsq, if_pos hyS1]
          linarith
    · rw [if_neg hadj]
      linarith
  have c1 : (S1.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
  have c2 : (S2.card : ℝ) ≤ 2 * n := by exact_mod_cast hcard2
  calc (∑ y : DyckWordN n, if Adj n x y then (tf hn x - tf hn y) ^ 2 / 2 else 0)
      ≤ ∑ y : DyckWordN n,
          (2 * (if y ∈ S1 then (1 : ℝ) else 0) + (1 / 2) * (if y ∈ S2 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun y _ => key y)
    _ = 2 * (S1.card : ℝ) + (1 / 2) * (S2.card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mem_boole,
          sum_mem_boole]
    _ ≤ 2 + (n : ℝ) := by linarith

/-! ## The non-mixed rows, charged to the mixed side by symmetry -/

lemma sum_tf_sq (hn : 2 ≤ n) :
    ∑ x : DyckWordN n, tf hn x ^ 2
      = ((univ.filter fun x : DyckWordN n => x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)).card : ℝ) := by
  have h : ∀ x : DyckWordN n,
      tf hn x ^ 2 = if x.1 (bpos1 hn) ≠ x.1 (bpos2 hn) then (1 : ℝ) else 0 := by
    intro x
    rw [tf_sq]
    by_cases h : x.1 (bpos1 hn) = x.1 (bpos2 hn)
    · rw [if_pos h, if_neg (not_not_intro h)]
    · rw [if_neg h, if_pos h]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_boole]

lemma tf_dirichlet_nonmixed (hn : 2 ≤ n) :
    (∑ x ∈ univ.filter (fun x : DyckWordN n => ¬ (x.1 (bpos1 hn) ≠ x.1 (bpos2 hn))),
        ∑ y : DyckWordN n, if Adj n x y then (tf hn x - tf hn y) ^ 2 / 2 else 0)
      ≤ (n : ℝ) * ∑ y : DyckWordN n, tf hn y ^ 2 := by
  classical
  set NM : Finset (DyckWordN n) :=
    univ.filter (fun x : DyckWordN n => ¬ (x.1 (bpos1 hn) ≠ x.1 (bpos2 hn))) with hNM
  have hrw : ∀ x ∈ NM, (∑ y : DyckWordN n, if Adj n x y then (tf hn x - tf hn y) ^ 2 / 2 else 0)
      = ∑ y : DyckWordN n, if Adj n x y then tf hn y ^ 2 / 2 else 0 := by
    intro x hx
    have hx0 : tf hn x = 0 := by
      rw [hNM, mem_filter] at hx
      exact (tf_eq_zero_iff hn x).mpr (not_not.mp hx.2)
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : Adj n x y
    · rw [if_pos hadj, if_pos hadj, hx0]; ring
    · rw [if_neg hadj, if_neg hadj]
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : y.1 (bpos1 hn) = y.1 (bpos2 hn)
  · have h0 : tf hn y = 0 := (tf_eq_zero_iff hn y).mpr hy
    have hz : ∀ x ∈ NM, (if Adj n x y then tf hn y ^ 2 / 2 else 0) = 0 := by
      intro x _
      rw [h0]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero, h0]
    norm_num
  · have hsq : tf hn y ^ 2 = 1 := tf_sq_eq_one hn hy
    have hsub : NM.filter (fun x => Adj n x y) ⊆
        univ.filter (fun x : DyckWordN n =>
          Adj n y x ∧ x.1 (bpos1 hn) = x.1 (bpos2 hn)) := by
      intro x hx
      rw [mem_filter] at hx
      rw [hNM, mem_filter] at hx
      rw [mem_filter]
      exact ⟨mem_univ _, adj_symm hx.2, not_not.mp hx.1.2⟩
    have hcard : (NM.filter (fun x => Adj n x y)).card ≤ 2 * n :=
      le_trans (Finset.card_le_card hsub) (card_nonmixed_nbrs hn y hy)
    have hcast : ((NM.filter (fun x => Adj n x y)).card : ℝ) ≤ 2 * n := by exact_mod_cast hcard
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsq]
    linarith

end Helpers

/-! ## The gap upper bound `gap(L_n) ≤ 2n + 2` -/

variable (n : ℕ)

/-- **Gap upper bound** `gap(L_n) ≤ 2n+2`, via the `±1` test function on one
clone block.  This is weaker than paper Proposition `prop:gapupper`
(`gap(L_n) ≤ n`), which is `gap_upper_exact` (`GapUpperExact.lean`). -/
theorem gap_upper (hn : 2 ≤ n) :
    ∃ f : DyckWordN n → ℝ, (∑ x, f x = 0) ∧ (∃ x, f x ≠ 0) ∧
      (∑ x, ∑ y, if Adj n x y then (f x - f y) ^ 2 / 2 else 0) ≤
        (2 * (n : ℝ) + 2) * ∑ x, f x ^ 2 := by
  refine ⟨tf hn, sum_tf_eq_zero hn, exists_tf_ne_zero hn, ?_⟩
  have hMcard := sum_tf_sq hn
  have hsplit := Finset.sum_filter_add_sum_filter_not univ
      (fun x : DyckWordN n => x.1 (bpos1 hn) ≠ x.1 (bpos2 hn))
      (fun x => ∑ y : DyckWordN n, if Adj n x y then (tf hn x - tf hn y) ^ 2 / 2 else 0)
  have hmix : (∑ x ∈ univ.filter (fun x : DyckWordN n => x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)),
      ∑ y : DyckWordN n, if Adj n x y then (tf hn x - tf hn y) ^ 2 / 2 else 0)
      ≤ (2 + (n : ℝ)) * ∑ x : DyckWordN n, tf hn x ^ 2 := by
    calc (∑ x ∈ univ.filter (fun x : DyckWordN n => x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)),
            ∑ y : DyckWordN n, if Adj n x y then (tf hn x - tf hn y) ^ 2 / 2 else 0)
        ≤ ∑ _x ∈ univ.filter (fun x : DyckWordN n => x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)),
            (2 + (n : ℝ)) :=
          Finset.sum_le_sum fun x hx => tf_dirichlet_mixed hn x (mem_filter.mp hx).2
      _ = ((univ.filter fun x : DyckWordN n => x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)).card : ℝ)
            * (2 + (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 + (n : ℝ)) * ∑ x : DyckWordN n, tf hn x ^ 2 := by rw [hMcard]; ring
  have hnon := tf_dirichlet_nonmixed hn
  linarith [hsplit, hmix, hnon]

end DyckCert
