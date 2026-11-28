/-
The clone-invariant sector of the Dyck chain **is** the weighted Motzkin chain
(paper §`app:sectors`, eq. `eq:quotient`).

A Dyck word of semilength `n` has a forced `U` at position `0` and a forced `D`
at position `2n−1`; the remaining `2n−2` letters split into `n−1` adjacent
blocks `{2j+1, 2j+2}`, and recording the number of `U`s per block gives the
occupancy map `occ : DyckWordN n → (Fin (n−1) → Fin 3)`.  The height dictionary

    height (2k+1) = 2 · mPartial 0 (occ w) k + 1

turns the Dyck constraints into the Motzkin constraints of `eq:EhL` and back
(`isDyck_iff_occ`), the fiber over an occupancy `c` has exactly `mWeight c`
elements (`card_fiber`), and the clone involutions act transitively on each
fiber, so a clone-invariant function descends.

Contents:

* the occupancy map `occState`, the height dictionary `height_dict`, the
  two-sided characterisation `isDyck_iff_occ` and the fiber count `card_fiber`;
  the descent of a clone-invariant function (`const_of_cloneInv`,
  `descend_occState`) and the resulting **norm identity** `nrm2_descend`;
* the two structural facts behind "exact quotient": transpositions inside a
  block do not change the occupancy (`occ_swap_inside`, `eq_of_swap_inside`),
  and a transposition across two distinct blocks realises exactly the Motzkin
  move `c ↦ c − e_i + e_j` (`occ_swap_across`), the number of such
  transpositions out of one lift being `c_i (2 − c_j)` (`card_move_choices`),
  each of them producing a genuine neighbour in the moved class
  (`isDyck_swap_move`, `adj_swap_move`) and distinct choices producing distinct
  neighbours (`move_choice_injective`);
* the converse, "every neighbour of a lift arises from such a choice"
  (`exists_pair_of_adj` together with `sum_blockpos`), with the two-sided
  legality criterion `isDyck_swap_iff`;
* the **exact-quotient Dirichlet identity**

    `dirich_descend : dirich n f = nativeForm 0 (n−1) (descend n hn f)`

  for clone-invariant `f`, an equality with no loss and no extra normalising
  factor; the companion **mean identity** `sum_descend`; and the `n = 2` base
  case of the invariant-sector argument, `cloneInv_meanZero_eq_zero_two`.

Nothing in this file is admitted or assumed.
-/
import Dyckcert.SpectralGap.Sectors
import Dyckcert.SpectralGap.Motzkin
namespace DyckCert

open Finset

variable {n : ℕ}

/-! ## Block positions -/

/-- First position of block `j`: `2j+1`. -/
def bp1 (n : ℕ) (j : Fin (n - 1)) : Fin (2 * n) :=
  ⟨2 * (j : ℕ) + 1, by have := j.isLt; omega⟩

/-- Second position of block `j`: `2j+2`. -/
def bp2 (n : ℕ) (j : Fin (n - 1)) : Fin (2 * n) :=
  ⟨2 * (j : ℕ) + 2, by have := j.isLt; omega⟩

@[simp] lemma bp1_val (n : ℕ) (j : Fin (n - 1)) : ((bp1 n j : Fin (2 * n)) : ℕ) = 2 * (j : ℕ) + 1 :=
  rfl

@[simp] lemma bp2_val (n : ℕ) (j : Fin (n - 1)) : ((bp2 n j : Fin (2 * n)) : ℕ) = 2 * (j : ℕ) + 2 :=
  rfl

lemma bp1_lt_bp2 (n : ℕ) (j : Fin (n - 1)) : bp1 n j < bp2 n j := by
  simp [Fin.lt_def]

lemma bp1_ne_bp2 (n : ℕ) (j : Fin (n - 1)) : bp1 n j ≠ bp2 n j := ne_of_lt (bp1_lt_bp2 n j)

lemma bp_injective {n : ℕ} {i j : Fin (n - 1)} (h : bp1 n i = bp1 n j) : i = j := by
  have := congrArg (fun m : Fin (2 * n) => (m : ℕ)) h
  simp only [bp1_val] at this
  exact Fin.ext (by omega)

/-- Every position of a Dyck word is either the forced first letter, the forced
last letter, or lies in a unique block. -/
lemma pos_cases {n : ℕ} (hn : 1 ≤ n) (m : Fin (2 * n)) :
    (m : ℕ) = 0 ∨ (m : ℕ) = 2 * n - 1 ∨ ∃ j : Fin (n - 1), m = bp1 n j ∨ m = bp2 n j := by
  have hm := m.isLt
  rcases Nat.eq_zero_or_pos (m : ℕ) with h0 | h0
  · exact Or.inl h0
  by_cases hlast : (m : ℕ) = 2 * n - 1
  · exact Or.inr (Or.inl hlast)
  refine Or.inr (Or.inr ⟨⟨((m : ℕ) - 1) / 2, by omega⟩, ?_⟩)
  rcases Nat.even_or_odd (m : ℕ) with he | ho
  · obtain ⟨t, ht⟩ := he
    refine Or.inr (Fin.ext ?_)
    simp only [bp2_val]
    omega
  · obtain ⟨t, ht⟩ := ho
    refine Or.inl (Fin.ext ?_)
    simp only [bp1_val]
    omega

/-! ## The occupancy map -/

/-- Number of `U`s in a two-letter block. -/
def bcount (b1 b2 : Bool) : Fin 3 :=
  ⟨(if b1 then 1 else 0) + (if b2 then 1 else 0), by cases b1 <;> cases b2 <;> norm_num⟩

@[simp] lemma bcount_val (b1 b2 : Bool) :
    ((bcount b1 b2 : Fin 3) : ℕ) = (if b1 then 1 else 0) + (if b2 then 1 else 0) := rfl

/-- The occupancy vector of a word: the number of `U`s in each of the `n−1`
interior blocks. -/
def occ (n : ℕ) (w : Fin (2 * n) → Bool) : Fin (n - 1) → Fin 3 :=
  fun j => bcount (w (bp1 n j)) (w (bp2 n j))

@[simp] lemma occ_val (n : ℕ) (w : Fin (2 * n) → Bool) (j : Fin (n - 1)) :
    ((occ n w j : Fin 3) : ℕ)
      = (if w (bp1 n j) then 1 else 0) + (if w (bp2 n j) then 1 else 0) := rfl

/-! ## The forced letters and the height dictionary -/

/-- A Dyck word ends with a down-step. -/
lemma dyck_last_false (n : ℕ) (hn : 1 ≤ n) (w : Fin (2 * n) → Bool) (hw : IsDyck n w) :
    w ⟨2 * n - 1, by omega⟩ = false := by
  have hlt : 2 * n - 1 < 2 * n := by omega
  have hstep := height_succ n w (2 * n - 1) hlt
  have heq : 2 * n - 1 + 1 = 2 * n := by omega
  rw [heq, hw.2] at hstep
  have hpos := height_pos_of_odd n w hw (2 * n - 1) (by omega) (by omega)
  by_cases hb : w ⟨2 * n - 1, hlt⟩ = true
  · rw [hb] at hstep; simp at hstep; omega
  · simpa using hb

lemma height_bp1_step (n : ℕ) (w : Fin (2 * n) → Bool) (j : Fin (n - 1)) :
    height n w (2 * (j : ℕ) + 2)
      = height n w (2 * (j : ℕ) + 1) + (if w (bp1 n j) then (1 : ℤ) else -1) := by
  have hj := j.isLt
  have h := height_succ n w (2 * (j : ℕ) + 1) (by omega)
  have e : 2 * (j : ℕ) + 1 + 1 = 2 * (j : ℕ) + 2 := by omega
  rw [e] at h
  exact h

lemma height_bp2_step (n : ℕ) (w : Fin (2 * n) → Bool) (j : Fin (n - 1)) :
    height n w (2 * (j : ℕ) + 3)
      = height n w (2 * (j : ℕ) + 2) + (if w (bp2 n j) then (1 : ℤ) else -1) := by
  have hj := j.isLt
  have h := height_succ n w (2 * (j : ℕ) + 2) (by omega)
  have e : 2 * (j : ℕ) + 2 + 1 = 2 * (j : ℕ) + 3 := by omega
  rw [e] at h
  exact h

/-- Crossing one block changes the height by `2 c_j − 2`. -/
lemma height_block_step (n : ℕ) (w : Fin (2 * n) → Bool) (j : Fin (n - 1)) :
    height n w (2 * (j : ℕ) + 3)
      = height n w (2 * (j : ℕ) + 1) + (2 * ((occ n w j : ℕ) : ℤ) - 2) := by
  rw [height_bp2_step, height_bp1_step, occ_val]
  rcases Bool.eq_false_or_eq_true (w (bp1 n j)) with hb1 | hb1 <;>
    rcases Bool.eq_false_or_eq_true (w (bp2 n j)) with hb2 | hb2 <;>
      rw [hb1, hb2] <;> norm_num <;> ring

/-- **The height dictionary.**  For a word starting with `U`, the Motzkin
partial sum after `k` blocks is `(height at 2k+1 − 1)/2`. -/
lemma height_dict (n : ℕ) (hn : 1 ≤ n) (w : Fin (2 * n) → Bool)
    (h0 : w ⟨0, by omega⟩ = true) :
    ∀ k, k ≤ n - 1 → height n w (2 * k + 1) = 2 * mPartial 0 (occ n w) k + 1 := by
  intro k
  induction k with
  | zero =>
      intro _
      have h := height_succ n w 0 (by omega)
      rw [height_zero] at h
      have h0' : w ⟨0, by omega⟩ = true := h0
      rw [h0'] at h
      simpa using h
  | succ m ih =>
      intro hm
      have hmlt : m < n - 1 := by omega
      have hprev := ih (by omega)
      have hstep := height_block_step n w ⟨m, hmlt⟩
      have hmp := mPartial_succ_of_lt 0 (occ n w) hmlt
      have e : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      rw [e]
      rw [hstep, hprev, hmp]
      ring

lemma height_ge_pred (n : ℕ) (w : Fin (2 * n) → Bool) (k : ℕ) (hk : k < 2 * n) :
    height n w k - 1 ≤ height n w (k + 1) := by
  have h := height_succ n w k hk
  rcases Bool.eq_false_or_eq_true (w ⟨k, hk⟩) with hb | hb <;> rw [hb] at h <;> simp at h <;> omega

/-- **The Dyck words are exactly the Motzkin occupancies.**  A word of length
`2n` is Dyck iff it starts with `U`, ends with `D`, and its occupancy vector
satisfies the constraints `eq:EhL` at height `0`. -/
theorem isDyck_iff_occ (n : ℕ) (hn : 1 ≤ n) (w : Fin (2 * n) → Bool) :
    IsDyck n w ↔ (w ⟨0, by omega⟩ = true ∧ w ⟨2 * n - 1, by omega⟩ = false
      ∧ IsMotzkin 0 (occ n w)) := by
  constructor
  · intro hw
    have h0 : w ⟨0, by omega⟩ = true := dyck_zero_true n w hw (by omega)
    have hl := dyck_last_false n hn w hw
    refine ⟨h0, hl, fun k hk => ?_, ?_⟩
    · have hd := height_dict n hn w h0 k hk
      have hpos := height_pos_of_odd n w hw (2 * k + 1) (by omega) (by omega)
      omega
    · have hd := height_dict n hn w h0 (n - 1) le_rfl
      rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at hd
      have hstep := height_succ n w (2 * n - 1) (by omega)
      rw [show 2 * n - 1 + 1 = 2 * n by omega, hw.2, hl] at hstep
      simp at hstep
      omega
  · rintro ⟨h0, hl, hM⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hmp
        · have hk0 : k = 0 := by omega
          subst hk0
          rw [height_zero]
        · have hd := height_dict n hn w h0 (m - 1) (by omega)
          have hge := height_ge_pred n w (2 * (m - 1) + 1) (by omega)
          rw [show 2 * (m - 1) + 1 + 1 = k by omega] at hge
          have hnn := hM.1 (m - 1) (by omega)
          omega
      · subst hm
        have hd := height_dict n hn w h0 m (by omega)
        have hnn := hM.1 m (by omega)
        omega
    · have hd := height_dict n hn w h0 (n - 1) le_rfl
      rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at hd
      have hstep := height_succ n w (2 * n - 1) (by omega)
      rw [show 2 * n - 1 + 1 = 2 * n by omega, hl] at hstep
      simp at hstep
      have := hM.2
      omega

/-- The occupancy of a Dyck word is a Motzkin state. -/
theorem isMotzkin_occ (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) : IsMotzkin 0 (occ n x.1) :=
  ((isDyck_iff_occ n hn x.1).mp x.2).2.2

/-- The occupancy map into the Motzkin state space `E_{0, n−1}` of `eq:EhL`. -/
def occState (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) : MotzkinState 0 (n - 1) :=
  ⟨occ n x.1, isMotzkin_occ n hn x⟩

@[simp] lemma occState_val (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    (occState n hn x).val = occ n x.1 := rfl

/-! ## Lifting an occupancy vector to a word -/

/-- The letters allowed as the *first* letter of a block with occupancy `a`:
forced `D` if `a = 0`, forced `U` if `a = 2`, free if `a = 1`. -/
def allowed (a : Fin 3) : Finset Bool :=
  if (a : ℕ) = 0 then {false} else if (a : ℕ) = 2 then {true} else Finset.univ

lemma card_allowed (a : Fin 3) : (allowed a).card = Nat.choose 2 (a : ℕ) := by
  fin_cases a <;> decide

/-- The letter of the lifted word at position `m`, given the occupancies `c` and
the choice `s` of first letters. -/
def liftLetter (n : ℕ) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool) (m : ℕ) : Bool :=
  if h : ((m - 1) / 2 < n - 1) ∧ 1 ≤ m then
    (if (m - 1) % 2 = 0 then s ⟨(m - 1) / 2, h.1⟩
     else decide ((c ⟨(m - 1) / 2, h.1⟩ : ℕ) = (if s ⟨(m - 1) / 2, h.1⟩ then 2 else 1)))
  else decide (m = 0)

/-- The word lifting the occupancy `c` with block choices `s`. -/
def lift (n : ℕ) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool) : Fin (2 * n) → Bool :=
  fun m => liftLetter n c s (m : ℕ)

lemma liftLetter_odd (n : ℕ) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool)
    (j : Fin (n - 1)) : liftLetter n c s (2 * (j : ℕ) + 1) = s j := by
  have hj := j.isLt
  have hc : ((2 * (j : ℕ) + 1 - 1) / 2 < n - 1) ∧ 1 ≤ 2 * (j : ℕ) + 1 := ⟨by omega, by omega⟩
  have he : (⟨(2 * (j : ℕ) + 1 - 1) / 2, hc.1⟩ : Fin (n - 1)) = j := by
    apply Fin.ext
    show (2 * (j : ℕ) + 1 - 1) / 2 = (j : ℕ)
    omega
  unfold liftLetter
  rw [dif_pos hc, if_pos (by omega : (2 * (j : ℕ) + 1 - 1) % 2 = 0), he]

lemma liftLetter_even (n : ℕ) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool)
    (j : Fin (n - 1)) :
    liftLetter n c s (2 * (j : ℕ) + 2)
      = decide ((c j : ℕ) = (if s j then 2 else 1)) := by
  have hj := j.isLt
  have hc : ((2 * (j : ℕ) + 2 - 1) / 2 < n - 1) ∧ 1 ≤ 2 * (j : ℕ) + 2 := ⟨by omega, by omega⟩
  have he : (⟨(2 * (j : ℕ) + 2 - 1) / 2, hc.1⟩ : Fin (n - 1)) = j := by
    apply Fin.ext
    show (2 * (j : ℕ) + 2 - 1) / 2 = (j : ℕ)
    omega
  unfold liftLetter
  rw [dif_pos hc, if_neg (by omega : ¬ (2 * (j : ℕ) + 2 - 1) % 2 = 0), he]

lemma liftLetter_zero (n : ℕ) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool) :
    liftLetter n c s 0 = true := by
  unfold liftLetter
  rw [dif_neg (by omega : ¬ (((0 - 1) / 2 < n - 1) ∧ 1 ≤ 0))]
  rfl

lemma liftLetter_last (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool) :
    liftLetter n c s (2 * n - 1) = false := by
  unfold liftLetter
  rw [dif_neg (by omega : ¬ (((2 * n - 1 - 1) / 2 < n - 1) ∧ 1 ≤ 2 * n - 1))]
  simp only [decide_eq_false_iff_not]
  omega

@[simp] lemma lift_bp1 (n : ℕ) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool)
    (j : Fin (n - 1)) : lift n c s (bp1 n j) = s j := liftLetter_odd n c s j

@[simp] lemma lift_bp2 (n : ℕ) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool)
    (j : Fin (n - 1)) :
    lift n c s (bp2 n j) = decide ((c j : ℕ) = (if s j then 2 else 1)) :=
  liftLetter_even n c s j

/-- The occupancy of a lift is what it was lifted from. -/
lemma occ_lift (n : ℕ) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool)
    (hs : ∀ j, s j ∈ allowed (c j)) : occ n (lift n c s) = c := by
  funext j
  have h := hs j
  have h3 : ((c j : Fin 3) : ℕ) < 3 := (c j).isLt
  apply Fin.ext
  rw [occ_val, lift_bp1, lift_bp2]
  by_cases h0 : ((c j : Fin 3) : ℕ) = 0
  · have hsj : s j = false := by simp [allowed, h0] at h; exact h
    rw [hsj, h0]; norm_num
  · by_cases h2 : ((c j : Fin 3) : ℕ) = 2
    · have hsj : s j = true := by simp [allowed, h0, h2] at h; exact h
      rw [hsj, h2]; norm_num
    · have h1 : ((c j : Fin 3) : ℕ) = 1 := by omega
      rw [h1]
      rcases Bool.eq_false_or_eq_true (s j) with hsj | hsj <;> rw [hsj] <;> norm_num

/-- The first letter of a block is an allowed letter for its occupancy. -/
lemma bp1_mem_allowed (n : ℕ) (w : Fin (2 * n) → Bool) (j : Fin (n - 1)) :
    w (bp1 n j) ∈ allowed (occ n w j) := by
  unfold allowed
  rcases Bool.eq_false_or_eq_true (w (bp1 n j)) with hb1 | hb1 <;>
    rcases Bool.eq_false_or_eq_true (w (bp2 n j)) with hb2 | hb2 <;>
      simp [occ_val, hb1, hb2]

/-- A word with the forced first and last letters is the lift of its own
occupancy along its first block letters. -/
lemma lift_occ (n : ℕ) (hn : 1 ≤ n) (w : Fin (2 * n) → Bool)
    (h0 : w ⟨0, by omega⟩ = true) (hl : w ⟨2 * n - 1, by omega⟩ = false) :
    lift n (occ n w) (fun j => w (bp1 n j)) = w := by
  funext m
  rcases pos_cases hn m with hm | hm | ⟨j, hj | hj⟩
  · have hme : m = ⟨0, by omega⟩ := Fin.ext hm
    rw [hme, h0]
    exact liftLetter_zero n _ _
  · have hme : m = ⟨2 * n - 1, by omega⟩ := Fin.ext hm
    rw [hme, hl]
    exact liftLetter_last n hn _ _
  · rw [hj, lift_bp1]
  · rw [hj, lift_bp2]
    rcases Bool.eq_false_or_eq_true (w (bp1 n j)) with hb1 | hb1 <;>
      rcases Bool.eq_false_or_eq_true (w (bp2 n j)) with hb2 | hb2 <;>
        simp [occ_val, hb1, hb2]

/-- Every legal lift is a Dyck word. -/
lemma isDyck_lift (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → Fin 3) (s : Fin (n - 1) → Bool)
    (hc : IsMotzkin 0 c) (hs : ∀ j, s j ∈ allowed (c j)) : IsDyck n (lift n c s) := by
  rw [isDyck_iff_occ n hn]
  refine ⟨liftLetter_zero n c s, liftLetter_last n hn c s, ?_⟩
  rw [occ_lift n c s hs]
  exact hc

/-- Two Dyck words with the same occupancy and the same first block letters are
equal. -/
lemma word_ext_of_occ (n : ℕ) (hn : 1 ≤ n) (x y : DyckWordN n)
    (hocc : occ n x.1 = occ n y.1) (hs : ∀ j, x.1 (bp1 n j) = y.1 (bp1 n j)) : x = y := by
  have hx := (isDyck_iff_occ n hn x.1).mp x.2
  have hy := (isDyck_iff_occ n hn y.1).mp y.2
  have key : lift n (occ n x.1) (fun j => x.1 (bp1 n j))
      = lift n (occ n y.1) (fun j => y.1 (bp1 n j)) := by
    rw [hocc]
    congr 1
    funext j
    exact hs j
  exact Subtype.ext
    ((lift_occ n hn x.1 hx.1 hx.2.1).symm.trans (key.trans (lift_occ n hn y.1 hy.1 hy.2.1)))

/-! ## Fiber counting -/

/-- **Fiber counting.**  The number of Dyck words with a prescribed occupancy
`C` is exactly the Motzkin weight `w(C) = ∏ᵢ C(2, Cᵢ)` of `eq:weights`. -/
theorem card_fiber (n : ℕ) (hn : 1 ≤ n) (C : MotzkinState 0 (n - 1)) :
    (univ.filter (fun x : DyckWordN n => occState n hn x = C)).card = mWeight C.val := by
  classical
  have hcard : (univ.filter (fun x : DyckWordN n => occState n hn x = C)).card
      = (Fintype.piFinset (fun _ : Fin (n - 1) => (univ : Finset Bool))
          |>.filter (fun s => ∀ j, s j ∈ allowed (C.val j))).card := by
    refine Finset.card_bij (fun x _ => fun j => x.1 (bp1 n j)) ?_ ?_ ?_
    · intro x hx
      have hox : occ n x.1 = C.val := congrArg MotzkinState.val (mem_filter.mp hx).2
      simp only [mem_filter, Fintype.mem_piFinset, mem_univ]
      refine ⟨fun _ => trivial, fun j => ?_⟩
      rw [← hox]
      exact bp1_mem_allowed n x.1 j
    · intro x hx y hy hxy
      have hox : occ n x.1 = C.val := congrArg MotzkinState.val (mem_filter.mp hx).2
      have hoy : occ n y.1 = C.val := congrArg MotzkinState.val (mem_filter.mp hy).2
      exact word_ext_of_occ n hn x y (hox.trans hoy.symm) (fun j => congrFun hxy j)
    · intro s hs
      have hs' : ∀ j, s j ∈ allowed (C.val j) := (mem_filter.mp hs).2
      refine ⟨⟨lift n C.val s, isDyck_lift n hn C.val s C.2 hs'⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact MotzkinState.ext (occ_lift n C.val s hs')
      · funext j
        exact lift_bp1 n C.val s j
  rw [hcard]
  have hfil : (Fintype.piFinset (fun _ : Fin (n - 1) => (univ : Finset Bool))
      |>.filter (fun s => ∀ j, s j ∈ allowed (C.val j)))
      = Fintype.piFinset (fun j : Fin (n - 1) => allowed (C.val j)) := by
    ext s
    simp [Fintype.mem_piFinset]
  rw [hfil, Fintype.card_piFinset, mWeight]
  exact Finset.prod_congr rfl fun j _ => card_allowed (C.val j)

/-! ## The clone involutions in block coordinates -/

/-- The index in `Fin n` of the interior block `j`. -/
def bidx (n : ℕ) (j : Fin (n - 1)) : Fin n := ⟨(j : ℕ), by have := j.isLt; omega⟩

lemma bidx_lt (n : ℕ) (j : Fin (n - 1)) : 2 * ((bidx n j : Fin n) : ℕ) + 2 < 2 * n := by
  have := j.isLt
  show 2 * (j : ℕ) + 2 < 2 * n
  omega

/-- The clone involution attached to the interior block `j`. -/
def cloneB (n : ℕ) (j : Fin (n - 1)) (x : DyckWordN n) : DyckWordN n := cloneMap n (bidx n j) x

lemma cloneB_apply (n : ℕ) (j : Fin (n - 1)) (x : DyckWordN n) (m : Fin (2 * n)) :
    (cloneB n j x).1 m = x.1 (Equiv.swap (bp1 n j) (bp2 n j) m) := by
  show cloneSwap n (bidx n j) x.1 m = _
  rw [cloneSwap_eq_comp, clonePos_of_lt (bidx n j) (bidx_lt n j)]
  rfl

@[simp] lemma cloneB_bp1 (n : ℕ) (j : Fin (n - 1)) (x : DyckWordN n) :
    (cloneB n j x).1 (bp1 n j) = x.1 (bp2 n j) := by
  rw [cloneB_apply, Equiv.swap_apply_left]

@[simp] lemma cloneB_bp2 (n : ℕ) (j : Fin (n - 1)) (x : DyckWordN n) :
    (cloneB n j x).1 (bp2 n j) = x.1 (bp1 n j) := by
  rw [cloneB_apply, Equiv.swap_apply_right]

lemma cloneB_other (n : ℕ) (j : Fin (n - 1)) (x : DyckWordN n) (m : Fin (2 * n))
    (h1 : m ≠ bp1 n j) (h2 : m ≠ bp2 n j) : (cloneB n j x).1 m = x.1 m := by
  rw [cloneB_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma bp1_ne_bp1 {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) : bp1 n i ≠ bp1 n j :=
  fun h => hij (bp_injective h)

lemma bp1_ne_bp2' {n : ℕ} (i j : Fin (n - 1)) : bp1 n i ≠ bp2 n j := by
  intro h
  have := congrArg (fun m : Fin (2 * n) => (m : ℕ)) h
  simp only [bp1_val, bp2_val] at this
  omega

lemma bp2_ne_bp2 {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) : bp2 n i ≠ bp2 n j := by
  intro h
  have := congrArg (fun m : Fin (2 * n) => (m : ℕ)) h
  simp only [bp2_val] at this
  exact hij (Fin.ext (by omega))

lemma cloneB_bp1_other (n : ℕ) {i j : Fin (n - 1)} (hij : i ≠ j) (x : DyckWordN n) :
    (cloneB n j x).1 (bp1 n i) = x.1 (bp1 n i) :=
  cloneB_other n j x _ (bp1_ne_bp1 hij) (bp1_ne_bp2' i j)

lemma cloneB_bp2_other (n : ℕ) {i j : Fin (n - 1)} (hij : i ≠ j) (x : DyckWordN n) :
    (cloneB n j x).1 (bp2 n i) = x.1 (bp2 n i) :=
  cloneB_other n j x _ (Ne.symm (bp1_ne_bp2' j i)) (bp2_ne_bp2 hij)

/-- The clone involutions preserve the occupancy: they act on the fibers. -/
lemma occ_cloneB (n : ℕ) (j : Fin (n - 1)) (x : DyckWordN n) :
    occ n (cloneB n j x).1 = occ n x.1 := by
  funext i
  apply Fin.ext
  rcases eq_or_ne i j with rfl | hij
  · rw [occ_val, occ_val, cloneB_bp1, cloneB_bp2]
    ring
  · rw [occ_val, occ_val, cloneB_bp1_other n hij, cloneB_bp2_other n hij]

/-- **Blocks where two words of the same occupancy differ are mixed blocks**,
and there the two letters are exchanged. -/
lemma block_mixed_of_ne (n : ℕ) (x y : DyckWordN n) (j : Fin (n - 1))
    (hocc : occ n x.1 j = occ n y.1 j) (hne : x.1 (bp1 n j) ≠ y.1 (bp1 n j)) :
    x.1 (bp2 n j) = y.1 (bp1 n j) ∧ x.1 (bp1 n j) = y.1 (bp2 n j)
      ∧ ((occ n x.1 j : Fin 3) : ℕ) = 1 := by
  have h : ((occ n x.1 j : Fin 3) : ℕ) = ((occ n y.1 j : Fin 3) : ℕ) :=
    congrArg (fun a : Fin 3 => (a : ℕ)) hocc
  rw [occ_val, occ_val] at h
  rw [occ_val]
  rcases Bool.eq_false_or_eq_true (x.1 (bp1 n j)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (x.1 (bp2 n j)) with h2 | h2 <;>
      rcases Bool.eq_false_or_eq_true (y.1 (bp1 n j)) with h3 | h3 <;>
        rcases Bool.eq_false_or_eq_true (y.1 (bp2 n j)) with h4 | h4 <;>
          rw [h1, h2, h3, h4] at h ⊢ <;> simp_all

/-! ## Transitivity on fibers and the descent -/

/-- Clone invariance of a function on Dyck words. -/
def CloneInv (n : ℕ) (f : DyckWordN n → ℝ) : Prop :=
  ∀ (j : Fin n) (x : DyckWordN n), f (cloneMap n j x) = f x

/-- The invariance hypothesis of `gap_of_invariant_sector` is clone invariance. -/
lemma cloneInv_of_cloneSwap {n : ℕ} {f : DyckWordN n → ℝ}
    (h : ∀ j : Fin n, ∀ x : DyckWordN n, ∀ hh : IsDyck n (cloneSwap n j x.1),
      f ⟨cloneSwap n j x.1, hh⟩ = f x) : CloneInv n f :=
  fun j x => h j x _

/-- The blocks in which two words differ (at their first letter). -/
def diffSet (n : ℕ) (x y : DyckWordN n) : Finset (Fin (n - 1)) :=
  univ.filter (fun j => x.1 (bp1 n j) ≠ y.1 (bp1 n j))

/-- **The clone involutions act transitively on each occupancy fiber.**
Consequently a clone-invariant function is constant on fibers. -/
theorem const_of_cloneInv (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f)
    (x y : DyckWordN n) (hocc : occ n x.1 = occ n y.1) : f x = f y := by
  suffices H : ∀ N : ℕ, ∀ x y : DyckWordN n, occ n x.1 = occ n y.1 →
      (diffSet n x y).card ≤ N → f x = f y from
    H (diffSet n x y).card x y hocc le_rfl
  intro N
  induction N with
  | zero =>
      intro x y hocc hcard
      have hz : diffSet n x y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hall : ∀ j, x.1 (bp1 n j) = y.1 (bp1 n j) := by
        intro j
        by_contra hj
        have hmem : j ∈ diffSet n x y := by simp [diffSet, hj]
        rw [hz] at hmem
        simp at hmem
      rw [word_ext_of_occ n hn x y hocc hall]
  | succ N ih =>
      intro x y hocc hcard
      by_cases hall : ∀ j, x.1 (bp1 n j) = y.1 (bp1 n j)
      · rw [word_ext_of_occ n hn x y hocc hall]
      · push_neg at hall
        obtain ⟨j, hj⟩ := hall
        have hmem : j ∈ diffSet n x y := by simp [diffSet, hj]
        have hpos : 0 < (diffSet n x y).card := Finset.card_pos.mpr ⟨j, hmem⟩
        have hbj : (cloneB n j x).1 (bp1 n j) = y.1 (bp1 n j) := by
          rw [cloneB_bp1]
          exact (block_mixed_of_ne n x y j (congrFun hocc j) hj).1
        have hocc' : occ n (cloneB n j x).1 = occ n y.1 := by rw [occ_cloneB]; exact hocc
        have hdiff : diffSet n (cloneB n j x) y = (diffSet n x y).erase j := by
          ext i
          simp only [diffSet, mem_filter, mem_univ, true_and, Finset.mem_erase]
          constructor
          · intro hi
            have hij : i ≠ j := by rintro rfl; exact hi hbj
            exact ⟨hij, by rwa [cloneB_bp1_other n hij] at hi⟩
          · rintro ⟨hij, hi⟩
            rwa [cloneB_bp1_other n hij]
        have hcard' : (diffSet n (cloneB n j x) y).card ≤ N := by
          rw [hdiff, Finset.card_erase_of_mem hmem]
          omega
        rw [← ih (cloneB n j x) y hocc' hcard']
        exact (hf (bidx n j) x).symm

/-- The canonical block choices for an occupancy vector (`UD` in mixed blocks). -/
def canonS {n : ℕ} (c : Fin (n - 1) → Fin 3) : Fin (n - 1) → Bool :=
  fun j => decide (((c j : Fin 3) : ℕ) = 2)

lemma canonS_mem {n : ℕ} (c : Fin (n - 1) → Fin 3) (j : Fin (n - 1)) :
    canonS c j ∈ allowed (c j) := by
  have h3 : ((c j : Fin 3) : ℕ) < 3 := (c j).isLt
  unfold allowed canonS
  by_cases h0 : ((c j : Fin 3) : ℕ) = 0 <;> by_cases h2 : ((c j : Fin 3) : ℕ) = 2 <;>
    simp [h0, h2]

/-- The canonical Dyck word lifting a Motzkin state. -/
def canonWord (n : ℕ) (hn : 1 ≤ n) (C : MotzkinState 0 (n - 1)) : DyckWordN n :=
  ⟨lift n C.val (canonS C.val), isDyck_lift n hn C.val (canonS C.val) C.2 (canonS_mem C.val)⟩

@[simp] lemma occState_canonWord (n : ℕ) (hn : 1 ≤ n) (C : MotzkinState 0 (n - 1)) :
    occState n hn (canonWord n hn C) = C :=
  MotzkinState.ext (occ_lift n C.val (canonS C.val) (canonS_mem C.val))

/-- The function induced on the Motzkin state space. -/
noncomputable def descend (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    MotzkinState 0 (n - 1) → ℝ := fun C => f (canonWord n hn C)

/-- A clone-invariant function is the pullback of its descent. -/
theorem descend_occState (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f)
    (x : DyckWordN n) : descend n hn f (occState n hn x) = f x := by
  refine const_of_cloneInv n hn f hf _ x ?_
  exact occ_lift n (occ n x.1) (canonS (occ n x.1)) (canonS_mem _)

/-! ## The norm identity -/

lemma sum_fiberwise (n : ℕ) (hn : 1 ≤ n) (F : DyckWordN n → ℝ) :
    ∑ C : MotzkinState 0 (n - 1),
        ∑ x ∈ univ.filter (fun x : DyckWordN n => occState n hn x = C), F x
      = ∑ x : DyckWordN n, F x :=
  Finset.sum_fiberwise_of_maps_to (fun x _ => mem_univ _) F

/-- **The norm identity**: for a clone-invariant `f`, the `ℓ²` norm on Dyck
words is the weighted `ℓ²` norm of its descent on Motzkin states, the weights
being `mWeight` of `eq:weights`. -/
theorem nrm2_descend (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f) :
    ∑ x : DyckWordN n, f x ^ 2
      = ∑ C : MotzkinState 0 (n - 1), (mWeight C.val : ℝ) * descend n hn f C ^ 2 := by
  rw [← sum_fiberwise n hn (fun x => f x ^ 2)]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hconst : ∀ x ∈ univ.filter (fun x : DyckWordN n => occState n hn x = C),
      f x ^ 2 = descend n hn f C ^ 2 := by
    intro x hx
    have hxC : occState n hn x = C := (mem_filter.mp hx).2
    rw [← hxC, descend_occState n hn f hf x]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_fiber n hn C, nsmul_eq_mul]

/-! ## Transpositions inside a block -/

lemma cloneB_eq_swapWord (n : ℕ) (j : Fin (n - 1)) (x : DyckWordN n) :
    (cloneB n j x).1 = swapWord n x.1 (bp1 n j) (bp2 n j) := by
  funext m
  rw [cloneB_apply]
  rfl

/-- **A transposition inside a block does not change the occupancy.**  Such a
move therefore connects two words of the same fiber, and contributes nothing to
the Dirichlet form of a clone-invariant function. -/
theorem occ_swap_inside (n : ℕ) (j : Fin (n - 1)) (x y : DyckWordN n)
    (hy : y.1 = swapWord n x.1 (bp1 n j) (bp2 n j)) : occ n y.1 = occ n x.1 := by
  rw [hy, ← cloneB_eq_swapWord]
  exact occ_cloneB n j x

theorem eq_of_swap_inside (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) (f : DyckWordN n → ℝ)
    (hf : CloneInv n f) (x y : DyckWordN n)
    (hy : y.1 = swapWord n x.1 (bp1 n j) (bp2 n j)) : f y = f x :=
  const_of_cloneInv n hn f hf y x (occ_swap_inside n j x y hy)

/-! ## Counting the positions of a block -/

/-- The two positions of block `i`, indexed by a boolean. -/
def bpos (n : ℕ) (i : Fin (n - 1)) (b : Bool) : Fin (2 * n) := if b then bp2 n i else bp1 n i

@[simp] lemma bpos_true (n : ℕ) (i : Fin (n - 1)) : bpos n i true = bp2 n i := rfl
@[simp] lemma bpos_false (n : ℕ) (i : Fin (n - 1)) : bpos n i false = bp1 n i := rfl

lemma card_up_block (n : ℕ) (w : Fin (2 * n) → Bool) (i : Fin (n - 1)) :
    (univ.filter (fun b : Bool => w (bpos n i b) = true)).card = ((occ n w i : Fin 3) : ℕ) := by
  rw [Finset.card_filter, Fintype.sum_bool, occ_val]
  rcases Bool.eq_false_or_eq_true (w (bp1 n i)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (w (bp2 n i)) with h2 | h2 <;>
      simp [bpos, h1, h2]

lemma card_down_block (n : ℕ) (w : Fin (2 * n) → Bool) (i : Fin (n - 1)) :
    (univ.filter (fun b : Bool => w (bpos n i b) = false)).card
      = 2 - ((occ n w i : Fin 3) : ℕ) := by
  rw [Finset.card_filter, Fintype.sum_bool, occ_val]
  rcases Bool.eq_false_or_eq_true (w (bp1 n i)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (w (bp2 n i)) with h2 | h2 <;>
      simp [bpos, h1, h2]

/-- **The multiplicity of the Motzkin move `i → j` out of a single word** is
`cᵢ (2 − cⱼ)`: that many choices of an occupied position of block `i` and a free
position of block `j`. -/
theorem card_move_choices (n : ℕ) (w : Fin (2 * n) → Bool) (i j : Fin (n - 1)) :
    (univ.filter (fun ab : Bool × Bool =>
        w (bpos n i ab.1) = true ∧ w (bpos n j ab.2) = false)).card
      = ((occ n w i : Fin 3) : ℕ) * (2 - ((occ n w j : Fin 3) : ℕ)) := by
  rw [← card_up_block n w i, ← card_down_block n w j, ← Finset.card_product]
  congr 1
  ext ab
  simp [Finset.mem_product]

/-! ## Transpositions across two blocks -/

lemma bp1_ne_bpos {n : ℕ} {k i : Fin (n - 1)} (hki : k ≠ i) (a : Bool) :
    bp1 n k ≠ bpos n i a := by
  cases a
  · exact bp1_ne_bp1 hki
  · exact bp1_ne_bp2' k i

lemma bp2_ne_bpos {n : ℕ} {k i : Fin (n - 1)} (hki : k ≠ i) (a : Bool) :
    bp2 n k ≠ bpos n i a := by
  cases a
  · exact Ne.symm (bp1_ne_bp2' i k)
  · exact bp2_ne_bp2 hki

lemma occ_le_one_of_false (n : ℕ) (w : Fin (2 * n) → Bool) (j : Fin (n - 1)) (b : Bool)
    (h : w (bpos n j b) = false) : ((occ n w j : Fin 3) : ℕ) ≤ 1 := by
  rw [occ_val]
  cases b
  · rw [bpos_false] at h
    rcases Bool.eq_false_or_eq_true (w (bp2 n j)) with h2 | h2 <;> rw [h, h2] <;> norm_num
  · rw [bpos_true] at h
    rcases Bool.eq_false_or_eq_true (w (bp1 n j)) with h2 | h2 <;> rw [h, h2] <;> norm_num

/-- Block `i` loses one unit of occupancy when its occupied position is swapped
against a `D` lying outside the block. -/
lemma occ_swap_block_pred (n : ℕ) (w : Fin (2 * n) → Bool) (i : Fin (n - 1)) (a : Bool)
    (q : Fin (2 * n)) (hq1 : q ≠ bp1 n i) (hq2 : q ≠ bp2 n i)
    (hwp : w (bpos n i a) = true) (hwq : w q = false) :
    ((occ n (swapWord n w (bpos n i a) q) i : Fin 3) : ℕ) + 1 = ((occ n w i : Fin 3) : ℕ) := by
  cases a
  · rw [bpos_false] at hwp ⊢
    have e1 : swapWord n w (bp1 n i) q (bp1 n i) = w q := swapWord_left n w _ _
    have e2 : swapWord n w (bp1 n i) q (bp2 n i) = w (bp2 n i) :=
      swapWord_apply_of_ne n w _ _ _ (Ne.symm (bp1_ne_bp2 n i)) (Ne.symm hq2)
    rw [occ_val, occ_val, e1, e2, hwq, hwp]
    rcases Bool.eq_false_or_eq_true (w (bp2 n i)) with h | h <;> rw [h] <;> norm_num
  · rw [bpos_true] at hwp ⊢
    have e1 : swapWord n w (bp2 n i) q (bp2 n i) = w q := swapWord_left n w _ _
    have e2 : swapWord n w (bp2 n i) q (bp1 n i) = w (bp1 n i) :=
      swapWord_apply_of_ne n w _ _ _ (bp1_ne_bp2 n i) (Ne.symm hq1)
    rw [occ_val, occ_val, e1, e2, hwq, hwp]
    rcases Bool.eq_false_or_eq_true (w (bp1 n i)) with h | h <;> rw [h] <;> norm_num

/-- Block `j` gains one unit of occupancy when a `U` from outside is swapped into
its free position. -/
lemma occ_swap_block_succ (n : ℕ) (w : Fin (2 * n) → Bool) (j : Fin (n - 1)) (b : Bool)
    (p : Fin (2 * n)) (hp1 : p ≠ bp1 n j) (hp2 : p ≠ bp2 n j)
    (hwp : w p = true) (hwq : w (bpos n j b) = false) :
    ((occ n (swapWord n w p (bpos n j b)) j : Fin 3) : ℕ) = ((occ n w j : Fin 3) : ℕ) + 1 := by
  cases b
  · rw [bpos_false] at hwq ⊢
    have e1 : swapWord n w p (bp1 n j) (bp1 n j) = w p := swapWord_right n w _ _
    have e2 : swapWord n w p (bp1 n j) (bp2 n j) = w (bp2 n j) :=
      swapWord_apply_of_ne n w _ _ _ (Ne.symm hp2) (Ne.symm (bp1_ne_bp2 n j))
    rw [occ_val, occ_val, e1, e2, hwq, hwp]
    rcases Bool.eq_false_or_eq_true (w (bp2 n j)) with h | h <;> rw [h] <;> norm_num
  · rw [bpos_true] at hwq ⊢
    have e1 : swapWord n w p (bp2 n j) (bp2 n j) = w p := swapWord_right n w _ _
    have e2 : swapWord n w p (bp2 n j) (bp1 n j) = w (bp1 n j) :=
      swapWord_apply_of_ne n w _ _ _ (Ne.symm hp1) (bp1_ne_bp2 n j)
    rw [occ_val, occ_val, e1, e2, hwq, hwp]
    rcases Bool.eq_false_or_eq_true (w (bp1 n j)) with h | h <;> rw [h] <;> norm_num

/-- **A transposition across two distinct blocks realises the Motzkin move**
`c ↦ c − e_i + e_j` of `eq:native`: a `U` of block `i` exchanged with a `D` of block
`j` moves exactly one unit of occupancy from `i` to `j`. -/
theorem occ_swap_across (n : ℕ) (w : Fin (2 * n) → Bool) {i j : Fin (n - 1)} (hij : i ≠ j)
    (a b : Bool) (hp : w (bpos n i a) = true) (hq : w (bpos n j b) = false) :
    occ n (swapWord n w (bpos n i a) (bpos n j b)) = moveFun (occ n w) i j := by
  funext k
  apply Fin.ext
  by_cases hki : k = i
  · subst hki
    rw [moveFun_self, fpred_val]
    have h := occ_swap_block_pred n w k a (bpos n j b)
      (Ne.symm (bp1_ne_bpos hij b)) (Ne.symm (bp2_ne_bpos hij b)) hp hq
    omega
  · by_cases hkj : k = j
    · subst hkj
      rw [moveFun_other (occ n w) hij, fsucc_val]
      have h := occ_swap_block_succ n w k b (bpos n i a)
        (Ne.symm (bp1_ne_bpos (Ne.symm hij) a)) (Ne.symm (bp2_ne_bpos (Ne.symm hij) a)) hp hq
      have h1 := occ_le_one_of_false n w k b hq
      omega
    · rw [moveFun_ne (occ n w) hki hkj, occ_val, occ_val,
        swapWord_apply_of_ne n w _ _ _ (bp1_ne_bpos hki a) (bp1_ne_bpos hkj b),
        swapWord_apply_of_ne n w _ _ _ (bp2_ne_bpos hki a) (bp2_ne_bpos hkj b)]

lemma bpos_ne_bpos {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) (a b : Bool) :
    bpos n i a ≠ bpos n j b := by
  cases a
  · exact bp1_ne_bpos hij b
  · exact bp2_ne_bpos hij b

lemma one_le_bpos_val (n : ℕ) (i : Fin (n - 1)) (a : Bool) :
    1 ≤ ((bpos n i a : Fin (2 * n)) : ℕ) ∧ ((bpos n i a : Fin (2 * n)) : ℕ) < 2 * n - 1 := by
  have hi := i.isLt
  cases a
  · rw [bpos_false, bp1_val]; omega
  · rw [bpos_true, bp2_val]; omega

lemma zero_ne_bpos (n : ℕ) (i : Fin (n - 1)) (a : Bool) (h : 0 < 2 * n) :
    (⟨0, h⟩ : Fin (2 * n)) ≠ bpos n i a := by
  intro he
  have hv := congrArg (fun m : Fin (2 * n) => (m : ℕ)) he
  have hb := one_le_bpos_val n i a
  simp only at hv
  omega

lemma last_ne_bpos (n : ℕ) (i : Fin (n - 1)) (a : Bool) (h : 2 * n - 1 < 2 * n) :
    (⟨2 * n - 1, h⟩ : Fin (2 * n)) ≠ bpos n i a := by
  intro he
  have hv := congrArg (fun m : Fin (2 * n) => (m : ℕ)) he
  have hb := one_le_bpos_val n i a
  simp only at hv
  omega

/-- The word obtained by moving one unit of occupancy from block `i` to block
`j` is again a Dyck word, as soon as the moved occupancy vector is Motzkin. -/
theorem isDyck_swap_move (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) {i j : Fin (n - 1)}
    (hij : i ≠ j) (a b : Bool) (hp : x.1 (bpos n i a) = true) (hq : x.1 (bpos n j b) = false)
    (hM : IsMotzkin 0 (moveFun (occ n x.1) i j)) :
    IsDyck n (swapWord n x.1 (bpos n i a) (bpos n j b)) := by
  rw [isDyck_iff_occ n hn]
  refine ⟨?_, ?_, ?_⟩
  · rw [swapWord_apply_of_ne n x.1 _ _ _ (zero_ne_bpos n i a (by omega))
      (zero_ne_bpos n j b (by omega))]
    exact dyck_zero_true n x.1 x.2 (by omega)
  · rw [swapWord_apply_of_ne n x.1 _ _ _ (last_ne_bpos n i a (by omega))
      (last_ne_bpos n j b (by omega))]
    exact dyck_last_false n hn x.1 x.2
  · rw [occ_swap_across n x.1 hij a b hp hq]
    exact hM

/-- **Each choice of an occupied slot of block `i` and a free slot of block `j`
produces a genuine neighbour in the moved occupancy class.**  Together with
`card_move_choices` and `move_choice_injective` this is the multiplicity
`cᵢ (2 − cⱼ)` of the Motzkin move `i → j` out of a single lift. -/
theorem adj_swap_move (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) {i j : Fin (n - 1)}
    (hij : i ≠ j) (a b : Bool) (hp : x.1 (bpos n i a) = true) (hq : x.1 (bpos n j b) = false)
    (hM : IsMotzkin 0 (moveFun (occ n x.1) i j)) :
    Adj n x ⟨swapWord n x.1 (bpos n i a) (bpos n j b), isDyck_swap_move n hn x hij a b hp hq hM⟩ := by
  set y : DyckWordN n := ⟨swapWord n x.1 (bpos n i a) (bpos n j b),
    isDyck_swap_move n hn x hij a b hp hq hM⟩ with hy
  have hpq : bpos n i a ≠ bpos n j b := bpos_ne_bpos hij a b
  have hval : y.1 (bpos n i a) = false := by
    show swapWord n x.1 (bpos n i a) (bpos n j b) (bpos n i a) = false
    rw [swapWord_left]
    exact hq
  refine (adj_iff x y).mpr ⟨?_, ?_⟩
  · intro he
    rw [he, hval] at hp
    exact Bool.noConfusion hp
  · rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ⟨_, _, hlt, rfl⟩
    · exact ⟨_, _, hgt, by rw [hy]; exact swapWord_comm n x.1 _ _⟩

/-- Distinct choices produce distinct neighbours. -/
theorem move_choice_injective (n : ℕ) (x : DyckWordN n) {i j : Fin (n - 1)} (hij : i ≠ j)
    (a b a' b' : Bool) (hp : x.1 (bpos n i a) = true) (hq : x.1 (bpos n j b) = false)
    (hp' : x.1 (bpos n i a') = true) (hq' : x.1 (bpos n j b') = false)
    (heq : swapWord n x.1 (bpos n i a) (bpos n j b)
      = swapWord n x.1 (bpos n i a') (bpos n j b')) : a = a' ∧ b = b' := by
  constructor
  · by_contra hne
    have hne' : bpos n i a ≠ bpos n i a' := by
      cases a <;> cases b <;> simp_all [bpos, bp1_ne_bp2 n i, Ne.symm (bp1_ne_bp2 n i)]
    have h1 : swapWord n x.1 (bpos n i a) (bpos n j b) (bpos n i a) = false := by
      rw [swapWord_left]; exact hq
    have h2 : swapWord n x.1 (bpos n i a') (bpos n j b') (bpos n i a) = true := by
      rw [swapWord_apply_of_ne n x.1 _ _ _ hne' (bpos_ne_bpos hij a b')]
      exact hp
    rw [heq, h2] at h1
    exact Bool.noConfusion h1
  · by_contra hne
    have hne' : bpos n j b ≠ bpos n j b' := by
      cases b <;> cases b' <;> simp_all [bpos, bp1_ne_bp2 n j, Ne.symm (bp1_ne_bp2 n j)]
    have h1 : swapWord n x.1 (bpos n i a) (bpos n j b) (bpos n j b) = true := by
      rw [swapWord_right]; exact hp
    have h2 : swapWord n x.1 (bpos n i a') (bpos n j b') (bpos n j b) = false := by
      rw [swapWord_apply_of_ne n x.1 _ _ _ (Ne.symm (bpos_ne_bpos hij a' b)) hne']
      exact hq
    rw [heq, h2] at h1
    exact Bool.noConfusion h1

/-! ## Mean-zero transfer across the quotient -/

/-- **The mean transfers across the quotient.**  For a clone-invariant `f`, the
plain sum over Dyck words is the `mWeight`-weighted sum of its descent over
Motzkin states.  In particular `∑ f = 0` iff the descent has weighted mean zero. -/
theorem sum_descend (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f) :
    ∑ x : DyckWordN n, f x
      = ∑ C : MotzkinState 0 (n - 1), (mWeight C.val : ℝ) * descend n hn f C := by
  rw [← sum_fiberwise n hn f]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hconst : ∀ x ∈ univ.filter (fun x : DyckWordN n => occState n hn x = C),
      f x = descend n hn f C := by
    intro x hx
    have hxC : occState n hn x = C := (mem_filter.mp hx).2
    rw [← hxC, descend_occState n hn f hf x]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_fiber n hn C, nsmul_eq_mul]

/-! ## The base case `n = 2` -/

/-- At `n = 2` there is a single interior block and the Motzkin constraint forces
its occupancy to be `1`: both Dyck words `UUDD`, `UDUD` lie in the same fiber. -/
lemma occ_two (x : DyckWordN 2) (j : Fin (2 - 1)) : ((occ 2 x.1 j : Fin 3) : ℕ) = 1 := by
  have hx : IsMotzkin 0 (occ 2 x.1) := isMotzkin_occ 2 (by norm_num) x
  have hlt : (0 : ℕ) < 2 - 1 := by norm_num
  have hstep := mPartial_succ_of_lt 0 (occ 2 x.1) hlt
  have hfin : mPartial 0 (occ 2 x.1) (0 + 1) = 0 := hx.2
  rw [hstep, mPartial_zero] at hfin
  have hj : j = ⟨0, hlt⟩ := Fin.ext (by have := j.isLt; omega)
  rw [hj]
  omega

/-- **The base case `n = 2` of the spectral gap.**  A clone-invariant function of
mean zero on `DyckWordN 2` vanishes identically: the clone involution at the
unique interior block exchanges `UUDD` and `UDUD`, so invariance forces the two
values to agree and mean zero forces them to vanish. -/
theorem cloneInv_meanZero_eq_zero_two (f : DyckWordN 2 → ℝ) (hf : CloneInv 2 f)
    (h0 : ∑ x, f x = 0) : ∀ x, f x = 0 := by
  intro x
  have hocc : ∀ y : DyckWordN 2, occ 2 y.1 = occ 2 x.1 := fun y =>
    funext fun j => Fin.ext ((occ_two y j).trans (occ_two x j).symm)
  have hconst : ∀ y ∈ (univ : Finset (DyckWordN 2)), f y = f x :=
    fun y _ => const_of_cloneInv 2 (by norm_num) f hf y x (hocc y)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at h0
  have hcard : 0 < (univ : Finset (DyckWordN 2)).card := Finset.card_pos.mpr ⟨x, mem_univ x⟩
  have hne : ((univ : Finset (DyckWordN 2)).card : ℝ) ≠ 0 :=
    ne_of_gt ((Nat.cast_pos (α := ℝ)).2 hcard)
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hne
  · exact h

/-! ## The exact-quotient Dirichlet identity: preliminaries -/

/-- A transposition of two equal letters does nothing. -/
lemma swapWord_eq_self (n : ℕ) (w : Fin (2 * n) → Bool) (p q : Fin (2 * n))
    (h : w p = w q) : swapWord n w p q = w := by
  funext m
  show w (Equiv.swap p q m) = w m
  rcases eq_or_ne m p with rfl | hmp
  · rw [Equiv.swap_apply_left]; exact h.symm
  · rcases eq_or_ne m q with rfl | hmq
    · rw [Equiv.swap_apply_right]; exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hmp hmq]

/-- `f` extended to all words by zero off the Dyck set; this keeps the sums below
free of dependent subtype proofs. -/
noncomputable def dext (n : ℕ) (f : DyckWordN n → ℝ) (w : Fin (2 * n) → Bool) : ℝ :=
  if h : IsDyck n w then f ⟨w, h⟩ else 0

lemma dext_eq (n : ℕ) (f : DyckWordN n → ℝ) (w : Fin (2 * n) → Bool) (h : IsDyck n w) :
    dext n f w = f ⟨w, h⟩ := dif_pos h

@[simp] lemma dext_val (n : ℕ) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    dext n f x.1 = f x := dext_eq n f x.1 x.2

/-- The `2(n−1)` block positions are pairwise distinct. -/
lemma bpos_inj (n : ℕ) {i j : Fin (n - 1)} {a b : Bool}
    (h : bpos n i a = bpos n j b) : i = j ∧ a = b := by
  have hv : ((bpos n i a : Fin (2 * n)) : ℕ) = ((bpos n j b : Fin (2 * n)) : ℕ) :=
    congrArg (fun m : Fin (2 * n) => (m : ℕ)) h
  cases a <;> cases b <;> simp only [bpos_false, bpos_true, bp1_val, bp2_val] at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · exact absurd hv (by omega)
  · exact absurd hv (by omega)
  · exact ⟨Fin.ext (by omega), rfl⟩

/-- **Summing over positions is summing over block positions**, for a summand
that vanishes at the two forced end positions. -/
lemma sum_blockpos (n : ℕ) (hn : 1 ≤ n) (Φ : Fin (2 * n) → ℝ)
    (h0 : ∀ p : Fin (2 * n), (p : ℕ) = 0 → Φ p = 0)
    (hl : ∀ p : Fin (2 * n), (p : ℕ) = 2 * n - 1 → Φ p = 0) :
    ∑ p : Fin (2 * n), Φ p = ∑ i : Fin (n - 1), ∑ a : Bool, Φ (bpos n i a) := by
  classical
  have hinj : ∀ u ∈ (univ : Finset (Fin (n - 1) × Bool)),
      ∀ v ∈ (univ : Finset (Fin (n - 1) × Bool)),
      bpos n u.1 u.2 = bpos n v.1 v.2 → u = v := by
    intro u _ v _ huv
    obtain ⟨h1, h2⟩ := bpos_inj n huv
    exact Prod.ext h1 h2
  have himg : ∑ p ∈ (univ : Finset (Fin (n - 1) × Bool)).image
      (fun u => bpos n u.1 u.2), Φ p
      = ∑ u : Fin (n - 1) × Bool, Φ (bpos n u.1 u.2) := Finset.sum_image hinj
  have hsub : ∑ p ∈ (univ : Finset (Fin (n - 1) × Bool)).image
      (fun u => bpos n u.1 u.2), Φ p = ∑ p : Fin (2 * n), Φ p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ hp
    rcases pos_cases hn p with hc | hc | ⟨j, hc | hc⟩
    · exact h0 p hc
    · exact hl p hc
    · exact absurd (Finset.mem_image.mpr ⟨(j, false), mem_univ _, hc.symm⟩) hp
    · exact absurd (Finset.mem_image.mpr ⟨(j, true), mem_univ _, hc.symm⟩) hp
  rw [← hsub, himg, Fintype.sum_prod_type]

/-! ## Neighbours of a word are exactly its legal `U`/`D` position pairs -/

/-- Swapping an occupied position against a free one always produces a genuine
neighbour, as soon as the result is Dyck. -/
lemma adj_of_pair (n : ℕ) (x : DyckWordN n) (p q : Fin (2 * n)) (hp : x.1 p = true)
    (hq : x.1 q = false) (hd : IsDyck n (swapWord n x.1 p q)) :
    Adj n x ⟨swapWord n x.1 p q, hd⟩ := by
  have hpq : p ≠ q := by intro h; rw [h, hq] at hp; exact Bool.noConfusion hp
  refine (adj_iff x _).mpr ⟨?_, ?_⟩
  · intro he
    have : x.1 p = swapWord n x.1 p q p := congrArg (fun z : DyckWordN n => z.1 p) he
    rw [swapWord_left, hq, hp] at this
    exact Bool.noConfusion this
  · rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ⟨p, q, hlt, rfl⟩
    · exact ⟨q, p, hgt, swapWord_comm n x.1 p q⟩

/-- Distinct `U`/`D` position pairs give distinct neighbours. -/
lemma pair_inj (n : ℕ) (x : DyckWordN n) {p q p' q' : Fin (2 * n)} (hp : x.1 p = true)
    (hq : x.1 q = false) (hp' : x.1 p' = true) (hq' : x.1 q' = false)
    (h : swapWord n x.1 p q = swapWord n x.1 p' q') : p = p' ∧ q = q' := by
  have hpq : p ≠ q := by intro hh; rw [hh, hq] at hp; exact Bool.noConfusion hp
  have hfirst : p = p' := by
    by_contra hne
    have h1 : swapWord n x.1 p q p = false := by rw [swapWord_left]; exact hq
    have h2 : swapWord n x.1 p' q' p = true := by
      rcases eq_or_ne p q' with rfl | hpq'
      · rw [swapWord_right]; exact hp'
      · rw [swapWord_apply_of_ne n x.1 _ _ _ hne hpq']; exact hp
    rw [h, h2] at h1
    exact Bool.noConfusion h1
  refine ⟨hfirst, ?_⟩
  by_contra hne
  have h1 : swapWord n x.1 p q q = true := by rw [swapWord_right]; exact hp
  have h2 : swapWord n x.1 p' q' q = false := by
    rcases eq_or_ne q p' with hqp' | hqp'
    · rw [hqp', swapWord_left]; exact hq'
    · rw [swapWord_apply_of_ne n x.1 _ _ _ hqp' hne]; exact hq
  rw [h, h2] at h1
  exact Bool.noConfusion h1

/-- Every neighbour arises from such a pair. -/
lemma exists_pair_of_adj (n : ℕ) (x y : DyckWordN n) (h : Adj n x y) :
    ∃ p q : Fin (2 * n), x.1 p = true ∧ x.1 q = false ∧ y.1 = swapWord n x.1 p q := by
  obtain ⟨hne, i, k, _, hy⟩ := (adj_iff x y).mp h
  have hik : x.1 i ≠ x.1 k := by
    intro he
    exact hne (Subtype.ext (by rw [hy, swapWord_eq_self n x.1 i k he]))
  rcases Bool.eq_false_or_eq_true (x.1 i) with hi | hi
  · refine ⟨i, k, hi, ?_, hy⟩
    rcases Bool.eq_false_or_eq_true (x.1 k) with hk | hk
    · exact absurd (hi.trans hk.symm) hik
    · exact hk
  · refine ⟨k, i, ?_, hi, ?_⟩
    · rcases Bool.eq_false_or_eq_true (x.1 k) with hk | hk
      · exact hk
      · exact absurd (hi.trans hk.symm) hik
    · rw [hy, swapWord_comm]

/-- **The Dirichlet sum at `x`, rewritten over ordered position pairs.**  The
neighbours of `x` are in bijection with the pairs `(p,q)` carrying `U` at `p` and
`D` at `q` whose transposition is again Dyck. -/
theorem sum_adj_eq_sum_pos (n : ℕ) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    ∑ y : DyckWordN n, (if Adj n x y then (f x - f y) ^ 2 else 0)
      = ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
          if x.1 p = true ∧ x.1 q = false ∧ IsDyck n (swapWord n x.1 p q)
          then (f x - dext n f (swapWord n x.1 p q)) ^ 2 else 0 := by
  classical
  have h1 : ∑ y : DyckWordN n, (if Adj n x y then (f x - f y) ^ 2 else 0)
      = ∑ y ∈ univ.filter (fun y : DyckWordN n => Adj n x y), (f x - f y) ^ 2 :=
    (Finset.sum_filter _ _).symm
  have h2 : (∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
      if x.1 p = true ∧ x.1 q = false ∧ IsDyck n (swapWord n x.1 p q)
      then (f x - dext n f (swapWord n x.1 p q)) ^ 2 else 0)
      = ∑ pq ∈ univ.filter (fun pq : Fin (2 * n) × Fin (2 * n) =>
          x.1 pq.1 = true ∧ x.1 pq.2 = false ∧ IsDyck n (swapWord n x.1 pq.1 pq.2)),
          (f x - dext n f (swapWord n x.1 pq.1 pq.2)) ^ 2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [h1, h2]
  refine (Finset.sum_bij (fun pq h => (⟨swapWord n x.1 pq.1 pq.2,
      (Finset.mem_filter.mp h).2.2.2⟩ : DyckWordN n)) ?_ ?_ ?_ ?_).symm
  · intro pq h
    obtain ⟨hp, hq, hd⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨mem_univ _, adj_of_pair n x pq.1 pq.2 hp hq hd⟩
  · intro pq h pq' h' he
    obtain ⟨hp, hq, -⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨hp', hq', -⟩ := (Finset.mem_filter.mp h').2
    have hw : swapWord n x.1 pq.1 pq.2 = swapWord n x.1 pq'.1 pq'.2 :=
      congrArg Subtype.val he
    obtain ⟨e1, e2⟩ := pair_inj n x hp hq hp' hq' hw
    exact Prod.ext e1 e2
  · intro y hy
    obtain ⟨p, q, hp, hq, hval⟩ := exists_pair_of_adj n x y (Finset.mem_filter.mp hy).2
    have hd : IsDyck n (swapWord n x.1 p q) := by rw [← hval]; exact y.2
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨mem_univ _, hp, hq, hd⟩, Subtype.ext hval.symm⟩
  · intro pq h
    rw [dext_eq n f _ (Finset.mem_filter.mp h).2.2.2]

/-! ## Only block positions contribute -/

/-- The summand of `sum_adj_eq_sum_pos`. -/
noncomputable def posTerm (n : ℕ) (f : DyckWordN n → ℝ) (x : DyckWordN n)
    (p q : Fin (2 * n)) : ℝ :=
  if x.1 p = true ∧ x.1 q = false ∧ IsDyck n (swapWord n x.1 p q)
  then (f x - dext n f (swapWord n x.1 p q)) ^ 2 else 0

lemma posTerm_left_zero (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (x : DyckWordN n)
    (p q : Fin (2 * n)) (hp : (p : ℕ) = 0) : posTerm n f x p q = 0 := by
  unfold posTerm
  rw [if_neg]
  rintro ⟨-, h2, h3⟩
  have hp0 : p = ⟨0, by omega⟩ := Fin.ext hp
  have hz := dyck_zero_true n (swapWord n x.1 p q) h3 (by omega)
  rw [← hp0, swapWord_left, h2] at hz
  exact Bool.noConfusion hz

lemma posTerm_left_last (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (x : DyckWordN n)
    (p q : Fin (2 * n)) (hp : (p : ℕ) = 2 * n - 1) : posTerm n f x p q = 0 := by
  unfold posTerm
  rw [if_neg]
  rintro ⟨h1, -, -⟩
  have hp0 : p = ⟨2 * n - 1, by omega⟩ := Fin.ext hp
  rw [hp0, dyck_last_false n hn x.1 x.2] at h1
  exact Bool.noConfusion h1

lemma posTerm_right_zero (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (x : DyckWordN n)
    (p q : Fin (2 * n)) (hq : (q : ℕ) = 0) : posTerm n f x p q = 0 := by
  unfold posTerm
  rw [if_neg]
  rintro ⟨-, h2, -⟩
  have hq0 : q = ⟨0, by omega⟩ := Fin.ext hq
  rw [hq0, dyck_zero_true n x.1 x.2 (by omega)] at h2
  exact Bool.noConfusion h2

lemma posTerm_right_last (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (x : DyckWordN n)
    (p q : Fin (2 * n)) (hq : (q : ℕ) = 2 * n - 1) : posTerm n f x p q = 0 := by
  unfold posTerm
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  have hq0 : q = ⟨2 * n - 1, by omega⟩ := Fin.ext hq
  have hz := dyck_last_false n hn (swapWord n x.1 p q) h3
  rw [← hq0, swapWord_right, h1] at hz
  exact Bool.noConfusion hz

/-- **Both swapped positions lie in interior blocks.** -/
theorem sum_pos_eq_sum_block (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    (∑ p : Fin (2 * n), ∑ q : Fin (2 * n), posTerm n f x p q)
      = ∑ i : Fin (n - 1), ∑ a : Bool, ∑ j : Fin (n - 1), ∑ b : Bool,
          posTerm n f x (bpos n i a) (bpos n j b) := by
  have hinner : ∀ p : Fin (2 * n), ∑ q : Fin (2 * n), posTerm n f x p q
      = ∑ j : Fin (n - 1), ∑ b : Bool, posTerm n f x p (bpos n j b) := by
    intro p
    exact sum_blockpos n hn _ (fun q hq => posTerm_right_zero n hn f x p q hq)
      (fun q hq => posTerm_right_last n hn f x p q hq)
  rw [Finset.sum_congr rfl fun p _ => hinner p]
  refine sum_blockpos n hn _ ?_ ?_
  · intro p hp
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
    exact posTerm_left_zero n hn f x p _ hp
  · intro p hp
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
    exact posTerm_left_last n hn f x p _ hp

lemma sum_adj_eq_sum_posTerm (n : ℕ) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    ∑ y : DyckWordN n, (if Adj n x y then (f x - f y) ^ 2 else 0)
      = ∑ p : Fin (2 * n), ∑ q : Fin (2 * n), posTerm n f x p q :=
  sum_adj_eq_sum_pos n f x

/-- **Transpositions inside one block contribute nothing** to the Dirichlet form
of a clone-invariant function. -/
lemma posTerm_diag_zero (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f)
    (x : DyckWordN n) (i : Fin (n - 1)) (a b : Bool) :
    posTerm n f x (bpos n i a) (bpos n i b) = 0 := by
  unfold posTerm
  split
  · rename_i hcond
    obtain ⟨h1, h2, hd⟩ := hcond
    have hab : a ≠ b := by
      rintro rfl
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hsw : swapWord n x.1 (bpos n i a) (bpos n i b)
        = swapWord n x.1 (bp1 n i) (bp2 n i) := by
      cases a <;> cases b
      · exact absurd rfl hab
      · rfl
      · exact swapWord_comm n x.1 _ _
      · exact absurd rfl hab
    have heq := eq_of_swap_inside n hn i f hf x
      ⟨swapWord n x.1 (bpos n i a) (bpos n i b), hd⟩ hsw
    rw [dext_eq n f _ hd, heq]
    ring
  · rfl

/-- **A transposition across two distinct blocks is exactly a Motzkin move.**
This is the two-sided version of `occ_swap_across`: the swap is Dyck precisely
when the moved occupancy is Motzkin, and its `f`-value is the descent evaluated
at the moved state. -/
lemma posTerm_offdiag (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f)
    (x : DyckWordN n) {i j : Fin (n - 1)} (hij : i ≠ j) (a b : Bool) :
    posTerm n f x (bpos n i a) (bpos n j b)
      = if h : x.1 (bpos n i a) = true ∧ x.1 (bpos n j b) = false
            ∧ IsMotzkin 0 (moveFun (occ n x.1) i j)
        then (f x - descend n hn f ⟨moveFun (occ n x.1) i j, h.2.2⟩) ^ 2 else 0 := by
  unfold posTerm
  by_cases hp : x.1 (bpos n i a) = true
  · by_cases hq : x.1 (bpos n j b) = false
    · by_cases hM : IsMotzkin 0 (moveFun (occ n x.1) i j)
      · have hd : IsDyck n (swapWord n x.1 (bpos n i a) (bpos n j b)) :=
          isDyck_swap_move n hn x hij a b hp hq hM
        have hval : dext n f (swapWord n x.1 (bpos n i a) (bpos n j b))
            = descend n hn f ⟨moveFun (occ n x.1) i j, hM⟩ := by
          rw [dext_eq n f _ hd, ← descend_occState n hn f hf ⟨_, hd⟩]
          exact congrArg (descend n hn f)
            (MotzkinState.ext (occ_swap_across n x.1 hij a b hp hq))
        rw [if_pos ⟨hp, hq, hd⟩, dif_pos ⟨hp, hq, hM⟩, hval]
      · have hnot : ¬ (x.1 (bpos n i a) = true ∧ x.1 (bpos n j b) = false
            ∧ IsDyck n (swapWord n x.1 (bpos n i a) (bpos n j b))) := by
          rintro ⟨-, -, hd⟩
          refine hM ?_
          rw [← occ_swap_across n x.1 hij a b hp hq]
          exact ((isDyck_iff_occ n hn _).mp hd).2.2
        rw [if_neg hnot, dif_neg (fun h => hM h.2.2)]
    · rw [if_neg (fun h => hq h.2.1), dif_neg (fun h => hq h.2.1)]
  · rw [if_neg (fun h => hp h.1), dif_neg (fun h => hp h.1)]

/-! ## The unweighted local native term -/

/-- The native term of `eq:native` with the state weight `w` stripped off. -/
noncomputable def mLoc {L : ℕ} (g : MotzkinState 0 L → ℝ) (X : MotzkinState 0 L)
    (i j : Fin L) : ℝ :=
  if h : MoveLegal 0 X.val i j then
    mRate X.val i j * (g X - g ⟨moveFun X.val i j, h.2⟩) ^ 2
  else 0

lemma nativeTerm_eq_mLoc {L : ℕ} (g : MotzkinState 0 L → ℝ) (X : MotzkinState 0 L)
    (i j : Fin L) : nativeTerm g X i j = (mWeight X.val : ℝ) * mLoc g X i j := by
  unfold nativeTerm mLoc w
  by_cases h : MoveLegal 0 X.val i j
  · rw [dif_pos h, dif_pos h]; ring
  · rw [dif_neg h, dif_neg h]; ring

/-- **The multiplicity of a Motzkin move out of one lift.**  Summing the two
block-slot choices turns the transposition count into the exchange rate
`cᵢ (2 − cⱼ)` of `eq:native`. -/
lemma sum_ab_posTerm (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f)
    (x : DyckWordN n) {i j : Fin (n - 1)} (hij : i ≠ j) :
    ∑ a : Bool, ∑ b : Bool, posTerm n f x (bpos n i a) (bpos n j b)
      = mLoc (descend n hn f) (occState n hn x) i j := by
  classical
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    posTerm_offdiag n hn f hf x hij a b]
  simp only [mLoc, occState_val]
  by_cases hM : IsMotzkin 0 (moveFun (occ n x.1) i j)
  · set K : ℝ := (f x - descend n hn f ⟨moveFun (occ n x.1) i j, hM⟩) ^ 2 with hK
    have hab : ∀ a b : Bool,
        (dite (x.1 (bpos n i a) = true ∧ x.1 (bpos n j b) = false
              ∧ IsMotzkin 0 (moveFun (occ n x.1) i j))
          (fun h => (f x - descend n hn f ⟨moveFun (occ n x.1) i j, h.2.2⟩) ^ 2)
          (fun _ => (0 : ℝ)))
        = if x.1 (bpos n i a) = true ∧ x.1 (bpos n j b) = false then K else 0 := by
      intro a b
      by_cases h1 : x.1 (bpos n i a) = true
      · by_cases h2 : x.1 (bpos n j b) = false
        · rw [dif_pos ⟨h1, h2, hM⟩, if_pos ⟨h1, h2⟩]
        · rw [dif_neg (fun h => h2 h.2.1), if_neg (fun h => h2 h.2)]
      · rw [dif_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hab a b,
      ← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const,
      card_move_choices n x.1 i j, nsmul_eq_mul, dif_pos ⟨hij, hM⟩]
    have hle : ((occ n x.1 j : Fin 3) : ℕ) ≤ 2 := Fin.is_le _
    have hcast : ((((occ n x.1 i : Fin 3) : ℕ) * (2 - ((occ n x.1 j : Fin 3) : ℕ)) : ℕ) : ℝ)
        = mRate (occ n x.1) i j := by
      rw [Nat.cast_mul, Nat.cast_sub hle]
      norm_num [mRate]
    rw [hcast, hK, descend_occState n hn f hf x]
  · have hz : ∀ a b : Bool,
        (dite (x.1 (bpos n i a) = true ∧ x.1 (bpos n j b) = false
              ∧ IsMotzkin 0 (moveFun (occ n x.1) i j))
          (fun h => (f x - descend n hn f ⟨moveFun (occ n x.1) i j, h.2.2⟩) ^ 2)
          (fun _ => (0 : ℝ))) = 0 := fun a b => dif_neg (fun h => hM h.2.2)
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hz a b,
      dif_neg (fun h : MoveLegal 0 (occ n x.1) i j => hM h.2)]
    simp

/-- **The local Dirichlet sum at one Dyck word is the local native sum at its
occupancy class** (with the state weight stripped, since one word is one lift). -/
theorem sum_adj_eq_sum_mLoc (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f)
    (x : DyckWordN n) :
    ∑ y : DyckWordN n, (if Adj n x y then (f x - f y) ^ 2 else 0)
      = ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
          mLoc (descend n hn f) (occState n hn x) i j := by
  rw [sum_adj_eq_sum_posTerm n f x, sum_pos_eq_sum_block n hn f x]
  have hswap : ∀ i : Fin (n - 1), (∑ a : Bool, ∑ j : Fin (n - 1), ∑ b : Bool,
        posTerm n f x (bpos n i a) (bpos n j b))
      = ∑ j : Fin (n - 1), ∑ a : Bool, ∑ b : Bool,
        posTerm n f x (bpos n i a) (bpos n j b) := fun i => Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ => hswap i]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne i j with rfl | hij
  · rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      posTerm_diag_zero n hn f hf x i a b]
    simp only [Finset.sum_const, smul_zero]
    have hz : mLoc (descend n hn f) (occState n hn x) i i = 0 := by
      unfold mLoc
      exact dif_neg (fun h => h.1 rfl)
    rw [hz]
  · exact sum_ab_posTerm n hn f hf x hij

/-- **The exact-quotient Dirichlet identity (paper eq. `eq:quotient`).**  On the
clone-invariant sector the Dirichlet form of the Dyck transposition chain is
*exactly* the native exchange form `eq:native` of the weighted Motzkin chain
`E_{0,n−1}`, with no loss and no extra normalising factor. -/
theorem dirich_descend (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f) :
    dirich n f = nativeForm 0 (n - 1) (descend n hn f) := by
  classical
  have h1 : ∀ x : DyckWordN n,
      (∑ y : DyckWordN n, if Adj n x y then (f x - f y) ^ 2 / 2 else 0)
      = (1 / 2) * ∑ y : DyckWordN n, (if Adj n x y then (f x - f y) ^ 2 else 0) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split <;> ring
  unfold dirich nativeForm
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun x _ => sum_adj_eq_sum_mLoc n hn f hf x,
    ← sum_fiberwise n hn (fun x => ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
      mLoc (descend n hn f) (occState n hn x) i j)]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hconst : ∀ x ∈ univ.filter (fun x : DyckWordN n => occState n hn x = C),
      (∑ i : Fin (n - 1), ∑ j : Fin (n - 1), mLoc (descend n hn f) (occState n hn x) i j)
        = ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), mLoc (descend n hn f) C i j := by
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_fiber n hn C, nsmul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (nativeTerm_eq_mLoc _ C i j).symm

/-! ## The two-sided form of the lifting step -/

/-- **A transposition across two blocks is Dyck exactly when the moved occupancy
is Motzkin.**  The `←` direction is `isDyck_swap_move`; the `→` direction is
`occ_swap_across` read through `isDyck_iff_occ`.  This is the converse that the
original development left unstated, and it is what makes the correspondence
between legal transpositions and legal Motzkin moves a bijection rather than an
injection. -/
theorem isDyck_swap_iff (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) {i j : Fin (n - 1)}
    (hij : i ≠ j) (a b : Bool) (hp : x.1 (bpos n i a) = true)
    (hq : x.1 (bpos n j b) = false) :
    IsDyck n (swapWord n x.1 (bpos n i a) (bpos n j b))
      ↔ IsMotzkin 0 (moveFun (occ n x.1) i j) := by
  constructor
  · intro hd
    rw [← occ_swap_across n x.1 hij a b hp hq]
    exact ((isDyck_iff_occ n hn _).mp hd).2.2
  · exact isDyck_swap_move n hn x hij a b hp hq

/-! ## Numeric anchors at `n = 3`

All four statements below are genuine `decide`-checked declarations (the kernel
enumerates `DyckWordN 3` and `E_{0,2}`), not comments. -/

/- `E_{0,2}` has exactly two states. -/
set_option maxRecDepth 100000 in
example : Fintype.card (MotzkinState 0 2) = 2 := by decide

/- Their weights of `eq:weights` are `4` (for `(1,1)`) and `1` (for `(2,0)`). -/
set_option maxRecDepth 100000 in
example : (univ.image (fun C : MotzkinState 0 2 => mWeight C.val)) = {4, 1} := by decide

/- `card_fiber` at `n = 3`, checked by enumeration. -/
set_option maxRecDepth 100000 in
example : ∀ C : MotzkinState 0 2,
    (univ.filter (fun x : DyckWordN 3 => occState 3 (by norm_num) x = C)).card
      = mWeight C.val := by decide

/- **The edge multiplicities carry no extra factor.**  Out of the single word of
occupancy `(2,0)` there are `c₀(2−c₁) = 2·2 = 4` transpositions into the class
`(1,1)`, and out of each of the four words of occupancy `(1,1)` there is
`c₁(2−c₀) = 1·1 = 1` transposition into the class `(2,0)`.  Both counts agree
with `mRate`, so `dirich` and `nativeForm 0 2` of the two-valued invariant
function are both `4(a−b)²`. -/
set_option maxRecDepth 100000 in
example : ∀ x : DyckWordN 3, ((occ 3 x.1 ⟨0, by norm_num⟩ : Fin 3) : ℕ) = 2 →
    (univ.filter (fun y : DyckWordN 3 =>
      Adj 3 x y ∧ ((occ 3 y.1 ⟨0, by norm_num⟩ : Fin 3) : ℕ) = 1)).card = 4 := by decide

set_option maxRecDepth 100000 in
example : ∀ x : DyckWordN 3, ((occ 3 x.1 ⟨0, by norm_num⟩ : Fin 3) : ℕ) = 1 →
    (univ.filter (fun y : DyckWordN 3 =>
      Adj 3 x y ∧ ((occ 3 y.1 ⟨0, by norm_num⟩ : Fin 3) : ℕ) = 2)).card = 1 := by decide

end DyckCert
