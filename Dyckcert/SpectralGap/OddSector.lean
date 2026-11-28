/-
Odd clone sectors (paper Lemma `lem:sectors`).

The proof uses a discrete intermediate-value property for heights, the legality
criterion for lowering swaps, the clone involution of a general block and the `n − 2`
neighbour count. The main theorem `oddSector_bound` is the last one in this file.
-/
import Dyckcert.SpectralGap.GapUpper
namespace DyckCert

open Finset

section Helpers

variable {n : ℕ}

/-! ## Parity and the intermediate value property for heights -/

/-- The height after `k` letters has the same parity as `k`. -/
lemma height_parity (n : ℕ) (w : Fin (2 * n) → Bool) :
    ∀ k : ℕ, k ≤ 2 * n → height n w k % 2 = (k : ℤ) % 2 := by
  intro k
  induction k with
  | zero => intro _; simp [height_zero]
  | succ k ih =>
    intro hk
    have hk' : k < 2 * n := by omega
    have hstep := height_succ n w k hk'
    have h := ih (by omega)
    cases hb : w ⟨k, hk'⟩ <;> rw [hb] at hstep <;> simp at hstep <;>
      push_cast <;> omega

/-- At an odd time a Dyck path is at height at least one. -/
lemma height_pos_of_odd (n : ℕ) (w : Fin (2 * n) → Bool) (hw : IsDyck n w) (k : ℕ)
    (hk : k ≤ 2 * n) (hodd : k % 2 = 1) : 1 ≤ height n w k := by
  have h1 := hw.1 k hk
  have h2 := height_parity n w k hk
  omega

/-- **Discrete intermediate value property**: every level between
`height n w k₀` and `height n w K` is attained somewhere in `[k₀, K]`. -/
lemma height_ivt (n : ℕ) (w : Fin (2 * n) → Bool) (l : ℤ) (k₀ : ℕ) :
    ∀ K : ℕ, K ≤ 2 * n → k₀ ≤ K → height n w k₀ ≤ l → l ≤ height n w K →
      ∃ k, k₀ ≤ k ∧ k ≤ K ∧ height n w k = l := by
  intro K
  induction K with
  | zero =>
    intro _ hk0 hlow hhigh
    have hz : k₀ = 0 := by omega
    subst hz
    exact ⟨0, le_rfl, le_rfl, by omega⟩
  | succ K ih =>
    intro hK hk0 hlow hhigh
    by_cases hcase : k₀ ≤ K
    · by_cases hc2 : l ≤ height n w K
      · obtain ⟨k, h1, h2, h3⟩ := ih (by omega) hcase hlow hc2
        exact ⟨k, h1, by omega, h3⟩
      · rw [not_le] at hc2
        have hK' : K < 2 * n := by omega
        have hstep := height_succ n w K hK'
        refine ⟨K + 1, by omega, le_rfl, ?_⟩
        cases hb : w ⟨K, hK'⟩ <;> rw [hb] at hstep <;> simp at hstep <;> omega
    · have hz : k₀ = K + 1 := by omega
      subst hz
      exact ⟨K + 1, le_rfl, le_rfl, by omega⟩

/-- The last time `≤ K` at which the path is at height `l` (junk value `0`
when the level is never attained). -/
def lastAtHeight (n : ℕ) (w : Fin (2 * n) → Bool) (K : ℕ) (l : ℤ) : ℕ :=
  Nat.findGreatest (fun k => height n w k = l) K

lemma lastAtHeight_le (n : ℕ) (w : Fin (2 * n) → Bool) (K : ℕ) (l : ℤ) :
    lastAtHeight n w K l ≤ K := Nat.findGreatest_le K

/-- **The open up-step at level `l`**: if `0 ≤ l < height n w K`, then the last
time `≤ K` at which the height is `l` occurs strictly before `K`, and the height
stays `> l` from there on up to `K`. -/
lemma lastAtHeight_spec (n : ℕ) (w : Fin (2 * n) → Bool) (K : ℕ) (hK : K ≤ 2 * n)
    (l : ℤ) (hl0 : 0 ≤ l) (hlt : l < height n w K) :
    lastAtHeight n w K l < K ∧ height n w (lastAtHeight n w K l) = l ∧
      ∀ k, lastAtHeight n w K l < k → k ≤ K → l < height n w k := by
  have hz : height n w 0 ≤ l := by rw [height_zero]; exact hl0
  obtain ⟨k₀, -, hk₀, hk₀v⟩ := height_ivt n w l 0 K hK (Nat.zero_le K) hz (le_of_lt hlt)
  have hspec : height n w (lastAtHeight n w K l) = l :=
    Nat.findGreatest_spec (P := fun k => height n w k = l) hk₀ hk₀v
  have hle : lastAtHeight n w K l ≤ K := lastAtHeight_le n w K l
  have hlt' : lastAtHeight n w K l < K := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · rw [h] at hspec; omega
  refine ⟨hlt', hspec, ?_⟩
  intro k hk1 hk2
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨k', hk'1, hk'2, hk'3⟩ := height_ivt n w l k K hK hk2 hcon (le_of_lt hlt)
  exact Nat.findGreatest_is_greatest (P := fun k => height n w k = l)
    (by omega : lastAtHeight n w K l < k') hk'2 hk'3

/-! ## Values of a transposed word -/

lemma swapWord_left (n : ℕ) (w : Fin (2 * n) → Bool) (i k : Fin (2 * n)) :
    swapWord n w i k i = w k := by simp [swapWord, Equiv.swap_apply_left]

lemma swapWord_right (n : ℕ) (w : Fin (2 * n) → Bool) (i k : Fin (2 * n)) :
    swapWord n w i k k = w i := by simp [swapWord, Equiv.swap_apply_right]

/-! ## Legality of a lowering swap -/

/-- **Lowering swap**: exchanging an up-step at `q` with a *later* down-step at
`b` preserves the Dyck property provided the height stays `≥ 2` throughout the
interval `(q, b]`, where it drops by two. -/
lemma isDyck_swap_of_lower (w : Fin (2 * n) → Bool) (hw : IsDyck n w)
    (q b : Fin (2 * n)) (hqb : q < b) (hq : w q = true) (hb : w b = false)
    (hmid : ∀ k : ℕ, (q : ℕ) < k → k ≤ (b : ℕ) → 2 ≤ height n w k) :
    IsDyck n (swapWord n w q b) := by
  have hne : b ≠ q := ne_of_gt hqb
  have hqb' : (q : ℕ) < (b : ℕ) := hqb
  have hkey : ∀ k : ℕ, height n (swapWord n w q b) k
      = height n w k + 2 * ((if (b : ℕ) < k then (1 : ℤ) else 0)
        - (if (q : ℕ) < k then (1 : ℤ) else 0)) := by
    intro k
    rw [swapWord_comm]
    exact height_swapWord n w b q hne hb hq k
  constructor
  · intro k hk
    rw [hkey k]
    by_cases h1 : (q : ℕ) < k
    · by_cases h2 : (b : ℕ) < k
      · simp only [h1, h2, if_true]
        have := hw.1 k hk; linarith
      · have := hmid k h1 (by omega)
        simp only [h1, h2, if_true, if_false]
        linarith
    · have h2 : ¬ ((b : ℕ) < k) := by omega
      simp only [h1, h2, if_false]
      have := hw.1 k hk; linarith
  · rw [hkey (2 * n), if_pos b.isLt, if_pos q.isLt]
    have := hw.2; linarith

/-- The open up-step at level `l`: it lies before the block, carries the letter
`U`, and the path stays above level `l` from it to the block. -/
lemma openStep_props (n : ℕ) (x : DyckWordN n) (J : ℕ) (hJ : 2 * J + 2 < 2 * n)
    (l : ℤ) (hl1 : 1 ≤ l) (hl2 : l < height n x.1 (2 * J + 1))
    (q : Fin (2 * n)) (hq : (q : ℕ) = lastAtHeight n x.1 (2 * J + 1) l) :
    (q : ℕ) < 2 * J + 1 ∧ x.1 q = true ∧
      ∀ k, (q : ℕ) < k → k ≤ 2 * J + 1 → l + 1 ≤ height n x.1 k := by
  obtain ⟨h1, h2, h3⟩ := lastAtHeight_spec n x.1 (2 * J + 1) (by omega) l (by omega) hl2
  rw [← hq] at h1 h2 h3
  refine ⟨h1, ?_, fun k hk1 hk2 => by have := h3 k hk1 hk2; omega⟩
  have hqlt : (q : ℕ) < 2 * n := q.isLt
  have hstep := height_succ n x.1 (q : ℕ) hqlt
  have hgt := h3 ((q : ℕ) + 1) (by omega) (by omega)
  have hqm : (⟨(q : ℕ), hqlt⟩ : Fin (2 * n)) = q := rfl
  rw [hqm, h2] at hstep
  cases hb : x.1 q
  · exfalso
    rw [hb] at hstep
    simp at hstep
    omega
  · rfl

/-- The `n − 2` selected outside positions of the paper's proof: the down-steps
before the block, the up-steps after the block, and the open up-steps rising to
levels `2, …, 2r+1`. -/
def openPos (n : ℕ) (x : DyckWordN n) (J : ℕ) (hJ : 2 * J + 2 < 2 * n) (l : ℕ) :
    Fin (2 * n) :=
  ⟨lastAtHeight n x.1 (2 * J + 1) (l : ℤ),
    lt_of_le_of_lt (lastAtHeight_le n x.1 (2 * J + 1) (l : ℤ)) (by omega)⟩

@[simp] lemma openPos_val (n : ℕ) (x : DyckWordN n) (J : ℕ) (hJ : 2 * J + 2 < 2 * n)
    (l : ℕ) : ((openPos n x J hJ l : Fin (2 * n)) : ℕ)
      = lastAtHeight n x.1 (2 * J + 1) (l : ℤ) := rfl

def selPos (n : ℕ) (x : DyckWordN n) (J : ℕ) (hJ : 2 * J + 2 < 2 * n) :
    Finset (Fin (2 * n)) :=
  ((univ.filter fun q : Fin (2 * n) => (q : ℕ) < 2 * J + 1 ∧ x.1 q = false) ∪
    (univ.filter fun q : Fin (2 * n) => 2 * J + 3 ≤ (q : ℕ) ∧ x.1 q = true)) ∪
  (Finset.Ico 1 (height n x.1 (2 * J + 1)).toNat).image (openPos n x J hJ)

/-- Two consecutive positions carrying different letters leave the height
unchanged across them. -/
lemma height_step2 (n : ℕ) (w : Fin (2 * n) → Bool) (p q : Fin (2 * n))
    (hpq : (p : ℕ) + 1 = (q : ℕ)) (hne : w p ≠ w q) :
    height n w ((q : ℕ) + 1) = height n w (p : ℕ) := by
  have e1 := height_succ n w (p : ℕ) p.isLt
  have e2 := height_succ n w (q : ℕ) q.isLt
  have hpe : (⟨(p : ℕ), p.isLt⟩ : Fin (2 * n)) = p := rfl
  have hqe : (⟨(q : ℕ), q.isLt⟩ : Fin (2 * n)) = q := rfl
  rw [hpe, hpq] at e1
  rw [hqe] at e2
  cases h1 : w p <;> cases h2 : w q <;> rw [h1] at e1 <;> rw [h2] at e2 <;>
    simp at e1 e2 <;> first | omega | exact absurd (h1.trans h2.symm) hne

/-! ## Adjacency produced by a legal swap -/

/-- A legal transposition of two positions carrying different letters produces a
neighbour in the legal-edge graph. -/
lemma adj_of_swapWord (x : DyckWordN n) (i k : Fin (2 * n))
    (hd : IsDyck n (swapWord n x.1 i k)) (hik : x.1 i ≠ x.1 k) :
    Adj n x ⟨swapWord n x.1 i k, hd⟩ := by
  have hne : i ≠ k := fun h => hik (by rw [h])
  have hval : swapWord n x.1 i k i = x.1 k := by
    simp [swapWord, Equiv.swap_apply_left]
  have hne2 : x ≠ (⟨swapWord n x.1 i k, hd⟩ : DyckWordN n) := by
    intro h
    have h2 : x.1 i = swapWord n x.1 i k i := congrArg (fun z : DyckWordN n => z.1 i) h
    rw [hval] at h2
    exact hik h2
  rcases lt_trichotomy i k with h | h | h
  · exact ⟨hne2, i, k, h, step_eq_of_legal x i k hd⟩
  · exact absurd h hne
  · refine ⟨hne2, k, i, h, ?_⟩
    have hd' : IsDyck n (swapWord n x.1 k i) := by rw [← swapWord_comm]; exact hd
    rw [step_eq_of_legal x k i hd']
    exact Subtype.ext (swapWord_comm n x.1 k i)

/-! ## The clone block of index `j` -/

/-- First position of clone block `j` (0-indexed `2j+1`). -/
def cpos1 (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) : Fin (2 * n) :=
  ⟨2 * (j : ℕ) + 1, by omega⟩

/-- Second position of clone block `j` (0-indexed `2j+2`). -/
def cpos2 (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) : Fin (2 * n) :=
  ⟨2 * (j : ℕ) + 2, hj⟩

@[simp] lemma cpos1_val (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) :
    ((cpos1 j hj : Fin (2 * n)) : ℕ) = 2 * (j : ℕ) + 1 := rfl

@[simp] lemma cpos2_val (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) :
    ((cpos2 j hj : Fin (2 * n)) : ℕ) = 2 * (j : ℕ) + 2 := rfl

lemma cpos1_lt_cpos2 (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) :
    cpos1 j hj < cpos2 j hj := by
  simp [Fin.lt_def]

lemma cloneSwap_eq (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) (w : Fin (2 * n) → Bool) :
    cloneSwap n j w = swapWord n w (cpos1 j hj) (cpos2 j hj) := by
  unfold cloneSwap swapWord cpos1 cpos2
  rw [dif_pos hj]

lemma cloneSwap_of_not (j : Fin n) (hj : ¬ (2 * (j : ℕ) + 2 < 2 * n))
    (w : Fin (2 * n) → Bool) : cloneSwap n j w = w := by
  unfold cloneSwap
  rw [dif_neg hj]

/-- **The clone involution preserves the Dyck property** (paper: swapping a
mixed block only changes the height at one odd-parity time, where it is `≥ 1`). -/
lemma isDyck_cloneSwap (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n)
    (w : Fin (2 * n) → Bool) (hw : IsDyck n w) : IsDyck n (cloneSwap n j w) := by
  rw [cloneSwap_eq j hj]
  have hlt : cpos1 j hj < cpos2 j hj := cpos1_lt_cpos2 j hj
  cases h1 : w (cpos1 j hj) <;> cases h2 : w (cpos2 j hj)
  · rw [swapWord_eq_of_eq w _ _ (by rw [h1, h2])]; exact hw
  · exact isDyck_swap_of_lt w hw _ _ hlt h1 h2
  · refine isDyck_swap_of_lower w hw _ _ hlt h1 h2 ?_
    intro k hk1 hk2
    rw [cpos1_val] at hk1
    rw [cpos2_val] at hk2
    have hkeq : k = 2 * (j : ℕ) + 2 := by omega
    subst hkeq
    have hH := height_pos_of_odd n w hw (2 * (j : ℕ) + 1) (by omega) (by omega)
    have hstep := height_succ n w (2 * (j : ℕ) + 1) (by omega)
    have hp1 : w ⟨2 * (j : ℕ) + 1, by omega⟩ = true := h1
    rw [hp1] at hstep
    simp only [if_true] at hstep
    have heq : 2 * (j : ℕ) + 1 + 1 = 2 * (j : ℕ) + 2 := by omega
    rw [heq] at hstep
    omega
  · rw [swapWord_eq_of_eq w _ _ (by rw [h1, h2])]; exact hw

lemma cpos1_ne_cpos2 (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) :
    cpos1 j hj ≠ cpos2 j hj := ne_of_lt (cpos1_lt_cpos2 j hj)

/-- **A selected move**: exchanging the outside position `q` with the block
position `c` carrying the opposite letter lands on a neighbour whose block
letters agree, and changes exactly the two positions `q` and `c`. -/
lemma sel_move (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) (x : DyckWordN n)
    (hmix : x.1 (cpos1 j hj) ≠ x.1 (cpos2 j hj))
    (c q : Fin (2 * n)) (hc : c = cpos1 j hj ∨ c = cpos2 j hj)
    (hq1 : q ≠ cpos1 j hj) (hq2 : q ≠ cpos2 j hj) (hopp : x.1 q ≠ x.1 c)
    (hd : IsDyck n (swapWord n x.1 q c)) :
    Adj n x (step n x q c) ∧
      (step n x q c).1 (cpos1 j hj) = (step n x q c).1 (cpos2 j hj) ∧
      (step n x q c).1 q ≠ x.1 q ∧
      ∀ m : Fin (2 * n), m ≠ q → m ≠ cpos1 j hj → m ≠ cpos2 j hj →
        (step n x q c).1 m = x.1 m := by
  have hne12 : cpos1 j hj ≠ cpos2 j hj := cpos1_ne_cpos2 j hj
  rw [step_eq_of_legal x q c hd]
  refine ⟨adj_of_swapWord x q c hd hopp, ?_, ?_, ?_⟩
  · show swapWord n x.1 q c (cpos1 j hj) = swapWord n x.1 q c (cpos2 j hj)
    rcases hc with rfl | rfl
    · rw [swapWord_right n x.1 q (cpos1 j hj),
        swapWord_apply_of_ne n x.1 q (cpos1 j hj) (cpos2 j hj) (Ne.symm hq2) hne12.symm]
      cases h1 : x.1 (cpos1 j hj) <;> cases h2 : x.1 (cpos2 j hj) <;> cases h3 : x.1 q <;>
        simp_all
    · rw [swapWord_apply_of_ne n x.1 q (cpos2 j hj) (cpos1 j hj) (Ne.symm hq1) hne12,
        swapWord_right n x.1 q (cpos2 j hj)]
      cases h1 : x.1 (cpos1 j hj) <;> cases h2 : x.1 (cpos2 j hj) <;> cases h3 : x.1 q <;>
        simp_all
  · show swapWord n x.1 q c q ≠ x.1 q
    rw [swapWord_left]
    exact fun h => hopp h.symm
  · intro m hm1 hm2 hm3
    refine swapWord_apply_of_ne n x.1 q c m hm1 ?_
    rcases hc with rfl | rfl
    · exact hm2
    · exact hm3

/-! ## The `n − 2` count -/

lemma card_union3 {α : Type*} [DecidableEq α] (A B C : Finset α)
    (h1 : Disjoint A B) (h2 : Disjoint (A ∪ B) C) :
    ((A ∪ B) ∪ C).card = A.card + B.card + C.card := by
  rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]

/-- **The height decomposition**: `(j − r) + (n − j − r − 2) + 2r = n − 2`.
The three families of selected outside positions are disjoint and together
number at least `n − 2`. -/
lemma card_selPos_ge (n : ℕ) (x : DyckWordN n) (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n)
    (hmix : x.1 (cpos1 j hj) ≠ x.1 (cpos2 j hj)) :
    (n : ℤ) - 2 ≤ ((selPos n x (j : ℕ) hj).card : ℤ) := by
  classical
  obtain ⟨A, B, C, hA, hB, hC, hsel⟩ :
      ∃ A B C : Finset (Fin (2 * n)),
        A = (univ.filter fun q : Fin (2 * n) => (q : ℕ) < 2 * (j : ℕ) + 1 ∧ x.1 q = false) ∧
        B = (univ.filter fun q : Fin (2 * n) => 2 * (j : ℕ) + 3 ≤ (q : ℕ) ∧ x.1 q = true) ∧
        C = (Finset.Ico 1 (height n x.1 (2 * (j : ℕ) + 1)).toNat).image
              (openPos n x (j : ℕ) hj) ∧
        selPos n x (j : ℕ) hj = (A ∪ B) ∪ C := ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  have hH1 : 1 ≤ height n x.1 (2 * (j : ℕ) + 1) :=
    height_pos_of_odd n x.1 x.2 _ (by omega) (by omega)
  have hH3 : height n x.1 (2 * (j : ℕ) + 3) = height n x.1 (2 * (j : ℕ) + 1) := by
    have h := height_step2 n x.1 (cpos1 j hj) (cpos2 j hj) (by rw [cpos1_val, cpos2_val]) hmix
    rw [cpos1_val, cpos2_val] at h
    have r : 2 * (j : ℕ) + 2 + 1 = 2 * (j : ℕ) + 3 := by omega
    rw [r] at h
    exact h
  -- membership in the third family
  have hCmem : ∀ q ∈ C, (q : ℕ) < 2 * (j : ℕ) + 1 ∧ x.1 q = true := by
    intro q hq
    rw [hC, Finset.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    rw [Finset.mem_Ico] at hl
    have hl1 : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl.1
    have hl2 : (l : ℤ) < height n x.1 (2 * (j : ℕ) + 1) := by
      have h2 := hl.2; omega
    obtain ⟨ha, hb, -⟩ :=
      openStep_props n x (j : ℕ) hj (l : ℤ) hl1 hl2 (openPos n x (j : ℕ) hj l) rfl
    exact ⟨ha, hb⟩
  -- disjointness
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqa hqb
    rw [hA, mem_filter] at hqa
    rw [hB, mem_filter] at hqb
    rw [hqa.2.2] at hqb
    simp at hqb
  have hdABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_right]
    intro q hqc hqab
    obtain ⟨hc1, hc2⟩ := hCmem q hqc
    rw [mem_union] at hqab
    rcases hqab with h | h
    · rw [hA, mem_filter] at h
      rw [hc2] at h
      simp at h
    · rw [hB, mem_filter] at h
      omega
  rw [hsel, card_union3 A B C hdAB hdABC]
  -- the three cardinalities
  have hAcard : 2 * (A.card : ℤ) = (2 * (j : ℕ) + 1 : ℤ) - height n x.1 (2 * (j : ℕ) + 1) := by
    have hdef : height n x.1 (2 * (j : ℕ) + 1)
        = ((univ.filter fun i : Fin (2 * n) =>
              (i : ℕ) < 2 * (j : ℕ) + 1 ∧ x.1 i = true).card : ℤ)
          - ((univ.filter fun i : Fin (2 * n) =>
              (i : ℕ) < 2 * (j : ℕ) + 1 ∧ x.1 i = false).card : ℤ) := rfl
    have hsplit := card_filter_lt_split (2 * n) (2 * (j : ℕ) + 1) x.1
    have hmin : min (2 * (j : ℕ) + 1) (2 * n) = 2 * (j : ℕ) + 1 := by omega
    rw [hmin] at hsplit
    rw [hA]
    omega
  have hBcard : 2 * (B.card : ℤ)
      = (2 * (n : ℤ) - 2 * (j : ℕ) - 3) - height n x.1 (2 * (j : ℕ) + 1) := by
    have hdef : height n x.1 (2 * (j : ℕ) + 3)
        = ((univ.filter fun i : Fin (2 * n) =>
              (i : ℕ) < 2 * (j : ℕ) + 3 ∧ x.1 i = true).card : ℤ)
          - ((univ.filter fun i : Fin (2 * n) =>
              (i : ℕ) < 2 * (j : ℕ) + 3 ∧ x.1 i = false).card : ℤ) := rfl
    have hsplit := card_filter_lt_split (2 * n) (2 * (j : ℕ) + 3) x.1
    have hmin : min (2 * (j : ℕ) + 3) (2 * n) = 2 * (j : ℕ) + 3 := by omega
    rw [hmin] at hsplit
    have hle := card_filter_le_split (2 * n) (2 * (j : ℕ) + 3) true x.1
    rw [card_true_of_isDyck x.1 x.2] at hle
    rw [hB]
    omega
  have hCinj : Set.InjOn (openPos n x (j : ℕ) hj)
      ↑(Finset.Ico 1 (height n x.1 (2 * (j : ℕ) + 1)).toNat) := by
    intro l hl l' hl' heq
    simp only [Finset.coe_Ico, Set.mem_Ico] at hl hl'
    obtain ⟨hl1, hl2⟩ := hl
    obtain ⟨hl'1, hl'2⟩ := hl'
    have h1 := (lastAtHeight_spec n x.1 (2 * (j : ℕ) + 1) (by omega) (l : ℤ)
      (by omega) (by omega)).2.1
    have h2 := (lastAtHeight_spec n x.1 (2 * (j : ℕ) + 1) (by omega) (l' : ℤ)
      (by omega) (by omega)).2.1
    have hveq : lastAtHeight n x.1 (2 * (j : ℕ) + 1) (l : ℤ)
        = lastAtHeight n x.1 (2 * (j : ℕ) + 1) (l' : ℤ) := by
      have := congrArg (fun z : Fin (2 * n) => (z : ℕ)) heq
      simpa [openPos] using this
    rw [hveq, h2] at h1
    exact_mod_cast h1.symm
  have hCcard : (C.card : ℤ) = (height n x.1 (2 * (j : ℕ) + 1)).toNat - 1 := by
    rw [hC, Finset.card_image_of_injOn hCinj, Nat.card_Ico]
    push_cast
    omega
  omega

/-- The three families making up `selPos`. -/
lemma mem_selPos_cases (n : ℕ) (x : DyckWordN n) (J : ℕ) (hJ : 2 * J + 2 < 2 * n)
    (q : Fin (2 * n)) (hq : q ∈ selPos n x J hJ) :
    ((q : ℕ) < 2 * J + 1 ∧ x.1 q = false) ∨
    (2 * J + 3 ≤ (q : ℕ) ∧ x.1 q = true) ∨
    ((q : ℕ) < 2 * J + 1 ∧ x.1 q = true ∧
      ∀ k, (q : ℕ) < k → k ≤ 2 * J + 1 → 2 ≤ height n x.1 k) := by
  simp only [selPos, mem_union] at hq
  rcases hq with (h | h) | h
  · rw [mem_filter] at h; exact Or.inl h.2
  · rw [mem_filter] at h; exact Or.inr (Or.inl h.2)
  · rw [Finset.mem_image] at h
    obtain ⟨l, hl, rfl⟩ := h
    rw [Finset.mem_Ico] at hl
    have hH1 : 1 ≤ height n x.1 (2 * J + 1) :=
      height_pos_of_odd n x.1 x.2 _ (by omega) (by omega)
    have hl1 : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl.1
    have hl2 : (l : ℤ) < height n x.1 (2 * J + 1) := by have := hl.2; omega
    obtain ⟨ha, hb, hc⟩ :=
      openStep_props n x J hJ (l : ℤ) hl1 hl2 (openPos n x J hJ l) rfl
    exact Or.inr (Or.inr ⟨ha, hb, fun k hk1 hk2 => by have := hc k hk1 hk2; omega⟩)

/-- **At least `n − 2` neighbours of a mixed state have an agreeing block.** -/
lemma nonmixed_nbrs_card_ge (n : ℕ) (x : DyckWordN n) (j : Fin n)
    (hj : 2 * (j : ℕ) + 2 < 2 * n) (hmix : x.1 (cpos1 j hj) ≠ x.1 (cpos2 j hj)) :
    (n : ℤ) - 2 ≤ ((univ.filter fun y : DyckWordN n =>
      Adj n x y ∧ y.1 (cpos1 j hj) = y.1 (cpos2 j hj)).card : ℤ) := by
  classical
  refine le_trans (card_selPos_ge n x j hj hmix) ?_
  obtain ⟨a, b, haU, hbD, hamem, hbmem⟩ :
      ∃ a b : Fin (2 * n), x.1 a = true ∧ x.1 b = false ∧
        (a = cpos1 j hj ∨ a = cpos2 j hj) ∧ (b = cpos1 j hj ∨ b = cpos2 j hj) := by
    cases h1 : x.1 (cpos1 j hj)
    · refine ⟨cpos2 j hj, cpos1 j hj, ?_, h1, Or.inr rfl, Or.inl rfl⟩
      cases h2 : x.1 (cpos2 j hj)
      · exact absurd (h1.trans h2.symm) hmix
      · rfl
    · refine ⟨cpos1 j hj, cpos2 j hj, h1, ?_, Or.inl rfl, Or.inr rfl⟩
      cases h2 : x.1 (cpos2 j hj)
      · rfl
      · exact absurd (h1.trans h2.symm) hmix
  have hane : a ≠ b := by intro h; rw [h, hbD] at haU; exact Bool.noConfusion haU
  have haval : 2 * (j : ℕ) + 1 ≤ (a : ℕ) := by
    rcases hamem with rfl | rfl <;> simp only [cpos1_val, cpos2_val] <;> omega
  have hbval1 : 2 * (j : ℕ) + 1 ≤ (b : ℕ) := by
    rcases hbmem with rfl | rfl <;> simp only [cpos1_val, cpos2_val] <;> omega
  have hbval2 : (b : ℕ) ≤ 2 * (j : ℕ) + 2 := by
    rcases hbmem with rfl | rfl <;> simp only [cpos1_val, cpos2_val] <;> omega
  have hbmid : ∀ k, 2 * (j : ℕ) + 1 < k → k ≤ (b : ℕ) → 2 ≤ height n x.1 k := by
    intro k hk1 hk2
    have hb2 : b = cpos2 j hj := by
      rcases hbmem with h | h
      · exfalso; rw [h] at hk2; simp only [cpos1_val] at hk2; omega
      · exact h
    have ha1 : a = cpos1 j hj := by
      rcases hamem with h | h
      · exact h
      · exact absurd (h.trans hb2.symm) hane
    have hkeq : k = 2 * (j : ℕ) + 2 := by
      rw [hb2] at hk2; simp only [cpos2_val] at hk2; omega
    subst hkeq
    have hH1 : 1 ≤ height n x.1 (2 * (j : ℕ) + 1) :=
      height_pos_of_odd n x.1 x.2 _ (by omega) (by omega)
    have hstep := height_succ n x.1 (2 * (j : ℕ) + 1) (by omega)
    have hval : x.1 (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) = true := by
      rw [ha1] at haU; exact haU
    rw [hval] at hstep
    simp only [if_true] at hstep
    have r : 2 * (j : ℕ) + 1 + 1 = 2 * (j : ℕ) + 2 := by omega
    rw [r] at hstep
    omega
  -- each selected position admits a legal exchange with its block partner
  have hkey : ∀ q ∈ selPos n x (j : ℕ) hj,
      (q ≠ cpos1 j hj ∧ q ≠ cpos2 j hj) ∧
      IsDyck n (swapWord n x.1 q (if x.1 q = false then a else b)) ∧
      x.1 q ≠ x.1 (if x.1 q = false then a else b) ∧
      ((if x.1 q = false then a else b) = cpos1 j hj ∨
        (if x.1 q = false then a else b) = cpos2 j hj) := by
    intro q hq
    rcases mem_selPos_cases n x (j : ℕ) hj q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have hpa : (if x.1 q = false then a else b) = a := if_pos h2
      rw [hpa]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, hamem⟩
      · intro he; rw [he] at h1; simp only [cpos1_val] at h1; omega
      · intro he; rw [he] at h1; simp only [cpos2_val] at h1; omega
      · exact isDyck_swap_of_lt x.1 x.2 q a (by simp only [Fin.lt_def]; omega) h2 haU
      · rw [h2, haU]; simp
    · have hpb : (if x.1 q = false then a else b) = b := if_neg (by rw [h2]; simp)
      rw [hpb]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, hbmem⟩
      · intro he; rw [he] at h1; simp only [cpos1_val] at h1; omega
      · intro he; rw [he] at h1; simp only [cpos2_val] at h1; omega
      · rw [swapWord_comm]
        exact isDyck_swap_of_lt x.1 x.2 b q (by simp only [Fin.lt_def]; omega) hbD h2
      · rw [h2, hbD]; simp
    · have hpb : (if x.1 q = false then a else b) = b := if_neg (by rw [h2]; simp)
      rw [hpb]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, hbmem⟩
      · intro he; rw [he] at h1; simp only [cpos1_val] at h1; omega
      · intro he; rw [he] at h1; simp only [cpos2_val] at h1; omega
      · refine isDyck_swap_of_lower x.1 x.2 q b (by simp only [Fin.lt_def]; omega) h2 hbD ?_
        intro k hk1 hk2
        by_cases hk : k ≤ 2 * (j : ℕ) + 1
        · exact h3 k hk1 hk
        · exact hbmid k (by omega) hk2
      · rw [h2, hbD]; simp
  have hmove : ∀ q ∈ selPos n x (j : ℕ) hj,
      Adj n x (step n x q (if x.1 q = false then a else b)) ∧
      (step n x q (if x.1 q = false then a else b)).1 (cpos1 j hj)
        = (step n x q (if x.1 q = false then a else b)).1 (cpos2 j hj) ∧
      (step n x q (if x.1 q = false then a else b)).1 q ≠ x.1 q ∧
      ∀ m : Fin (2 * n), m ≠ q → m ≠ cpos1 j hj → m ≠ cpos2 j hj →
        (step n x q (if x.1 q = false then a else b)).1 m = x.1 m := by
    intro q hq
    obtain ⟨⟨hq1, hq2⟩, hd, hopp, hcm⟩ := hkey q hq
    exact sel_move j hj x hmix _ q hcm hq1 hq2 hopp hd
  have hmaps : ∀ q ∈ selPos n x (j : ℕ) hj,
      (fun q => step n x q (if x.1 q = false then a else b)) q ∈
        univ.filter (fun y : DyckWordN n =>
          Adj n x y ∧ y.1 (cpos1 j hj) = y.1 (cpos2 j hj)) := by
    intro q hq
    obtain ⟨h1, h2, -, -⟩ := hmove q hq
    exact mem_filter.mpr ⟨mem_univ _, h1, h2⟩
  have hinj : Set.InjOn (fun q => step n x q (if x.1 q = false then a else b))
      ↑(selPos n x (j : ℕ) hj) := by
    intro q hq q' hq' heq
    by_contra hne
    obtain ⟨-, -, -, hfix⟩ := hmove q (Finset.mem_coe.mp hq)
    obtain ⟨-, -, hchg, -⟩ := hmove q' (Finset.mem_coe.mp hq')
    obtain ⟨⟨hq'1, hq'2⟩, -, -, -⟩ := hkey q' (Finset.mem_coe.mp hq')
    have h1 := hfix q' (Ne.symm hne) hq'1 hq'2
    have heq' : step n x q (if x.1 q = false then a else b)
        = step n x q' (if x.1 q' = false then a else b) := heq
    rw [heq'] at h1
    exact hchg h1
  have hcard := Finset.card_le_card_of_injOn
    (fun q => step n x q (if x.1 q = false then a else b)) hmaps hinj
  exact_mod_cast hcard

/-! ## The Dirichlet form on an odd sector -/

/-- **Row bound at a mixed state**: `2` from the internal (clone) edge plus
`1/2` from each of the at least `n − 2` selected external edges. -/
lemma odd_dirichlet_mixed (n : ℕ) (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n)
    (f : DyckWordN n → ℝ)
    (hz : ∀ y : DyckWordN n, y.1 (cpos1 j hj) = y.1 (cpos2 j hj) → f y = 0)
    (x : DyckWordN n) (hx : x.1 (cpos1 j hj) ≠ x.1 (cpos2 j hj))
    (z : DyckWordN n) (hadjz : Adj n x z) (hfz : f z = - f x)
    (hzmix : z.1 (cpos1 j hj) ≠ z.1 (cpos2 j hj)) :
    (2 + ((n : ℝ) - 2) / 2) * f x ^ 2 ≤
      ∑ y : DyckWordN n, if Adj n x y then (f x - f y) ^ 2 / 2 else 0 := by
  classical
  have hznot : z ∉ univ.filter (fun y : DyckWordN n =>
      Adj n x y ∧ y.1 (cpos1 j hj) = y.1 (cpos2 j hj)) := by
    rw [mem_filter]
    rintro ⟨-, -, h⟩
    exact hzmix h
  have hconst : ∀ y ∈ univ.filter (fun y : DyckWordN n =>
      Adj n x y ∧ y.1 (cpos1 j hj) = y.1 (cpos2 j hj)),
      (if Adj n x y then (f x - f y) ^ 2 / 2 else 0) = f x ^ 2 / 2 := by
    intro y hy
    rw [mem_filter] at hy
    rw [if_pos hy.2.1, hz y hy.2.2]
    ring
  have hsum : ∑ y ∈ insert z (univ.filter (fun y : DyckWordN n =>
      Adj n x y ∧ y.1 (cpos1 j hj) = y.1 (cpos2 j hj))),
      (if Adj n x y then (f x - f y) ^ 2 / 2 else 0)
      = 2 * f x ^ 2 + ((univ.filter (fun y : DyckWordN n =>
        Adj n x y ∧ y.1 (cpos1 j hj) = y.1 (cpos2 j hj))).card : ℝ) * (f x ^ 2 / 2) := by
    rw [Finset.sum_insert hznot, Finset.sum_congr rfl hconst, Finset.sum_const,
      nsmul_eq_mul, if_pos hadjz, hfz]
    ring
  have hle : ∑ y ∈ insert z (univ.filter (fun y : DyckWordN n =>
      Adj n x y ∧ y.1 (cpos1 j hj) = y.1 (cpos2 j hj))),
      (if Adj n x y then (f x - f y) ^ 2 / 2 else 0)
      ≤ ∑ y : DyckWordN n, if Adj n x y then (f x - f y) ^ 2 / 2 else 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => by
        by_cases h : Adj n x i
        · rw [if_pos h]; positivity
        · simp [h])
  have hcard : ((n : ℝ) - 2) ≤ ((univ.filter (fun y : DyckWordN n =>
      Adj n x y ∧ y.1 (cpos1 j hj) = y.1 (cpos2 j hj))).card : ℝ) := by
    have h := nonmixed_nbrs_card_ge n x j hj hx
    exact_mod_cast h
  nlinarith [sq_nonneg (f x), mul_nonneg (sub_nonneg.mpr hcard) (sq_nonneg (f x))]

/-- **The non-mixed rows**, charged back to the mixed side by symmetry of
adjacency: they contribute another `(n−2)/2` per mixed state. -/
lemma odd_dirichlet_nonmixed (n : ℕ) (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n)
    (f : DyckWordN n → ℝ)
    (hz : ∀ y : DyckWordN n, y.1 (cpos1 j hj) = y.1 (cpos2 j hj) → f y = 0) :
    ∑ y : DyckWordN n, ((n : ℝ) - 2) / 2 * f y ^ 2 ≤
      ∑ x ∈ univ.filter (fun x : DyckWordN n =>
        x.1 (cpos1 j hj) = x.1 (cpos2 j hj)),
        ∑ y : DyckWordN n, if Adj n x y then (f x - f y) ^ 2 / 2 else 0 := by
  classical
  have hrw : ∀ x ∈ univ.filter (fun x : DyckWordN n =>
      x.1 (cpos1 j hj) = x.1 (cpos2 j hj)),
      (∑ y : DyckWordN n, if Adj n x y then (f x - f y) ^ 2 / 2 else 0)
        = ∑ y : DyckWordN n, if Adj n x y then f y ^ 2 / 2 else 0 := by
    intro x hx
    rw [mem_filter] at hx
    have h0 : f x = 0 := hz x hx.2
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : Adj n x y
    · rw [if_pos hadj, if_pos hadj, h0]; ring
    · rw [if_neg hadj, if_neg hadj]
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : y.1 (cpos1 j hj) = y.1 (cpos2 j hj)
  · rw [hz y hy]
    simp
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hset : ((univ.filter (fun x : DyckWordN n =>
        x.1 (cpos1 j hj) = x.1 (cpos2 j hj))).filter (fun x => Adj n x y))
        = univ.filter (fun w : DyckWordN n =>
          Adj n y w ∧ w.1 (cpos1 j hj) = w.1 (cpos2 j hj)) := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨adj_symm h.2, h.1⟩, fun h => ⟨h.2, adj_symm h.1⟩⟩
    rw [hset]
    have hcard : ((n : ℝ) - 2) ≤ ((univ.filter (fun w : DyckWordN n =>
        Adj n y w ∧ w.1 (cpos1 j hj) = w.1 (cpos2 j hj))).card : ℝ) := by
      have h := nonmixed_nbrs_card_ge n y j hj hy
      exact_mod_cast h
    nlinarith [sq_nonneg (f y), mul_nonneg (sub_nonneg.mpr hcard) (sq_nonneg (f y))]

end Helpers

/-! ## The odd-sector bound -/

variable (n : ℕ)

/-- **Odd-sector bound** (paper Lemma `lem:sectors`): if `f` is odd under some clone
involution, then `⟨f, L_n f⟩ ≥ n‖f‖²`. -/
theorem oddSector_bound (hn : 2 ≤ n) (j : Fin n) (f : DyckWordN n → ℝ)
    (hodd : ∀ x : DyckWordN n, ∀ h : IsDyck n (cloneSwap n j x.1),
      f ⟨cloneSwap n j x.1, h⟩ = -f x) :
    (n : ℝ) * ∑ x, f x ^ 2 ≤
      ∑ x, ∑ y, if Adj n x y then (f x - f y) ^ 2 / 2 else 0 := by
  by_cases hj : 2 * (j : ℕ) + 2 < 2 * n
  · -- a genuine block: `f` vanishes off the mixed states
    have hz : ∀ y : DyckWordN n, y.1 (cpos1 j hj) = y.1 (cpos2 j hj) → f y = 0 := by
      intro y hy
      have hcs : cloneSwap n j y.1 = y.1 := by
        rw [cloneSwap_eq j hj]
        exact swapWord_eq_of_eq y.1 _ _ hy
      have hd : IsDyck n (cloneSwap n j y.1) := by rw [hcs]; exact y.2
      have h := hodd y hd
      rw [show (⟨cloneSwap n j y.1, hd⟩ : DyckWordN n) = y from Subtype.ext hcs] at h
      linarith
    have hmix1 : ∀ x ∈ univ.filter (fun x : DyckWordN n =>
        ¬ (x.1 (cpos1 j hj) = x.1 (cpos2 j hj))),
        (2 + ((n : ℝ) - 2) / 2) * f x ^ 2 ≤
          ∑ y : DyckWordN n, if Adj n x y then (f x - f y) ^ 2 / 2 else 0 := by
      intro x hx
      rw [mem_filter] at hx
      have hxm : x.1 (cpos1 j hj) ≠ x.1 (cpos2 j hj) := hx.2
      have hd : IsDyck n (swapWord n x.1 (cpos1 j hj) (cpos2 j hj)) := by
        have h := isDyck_cloneSwap j hj x.1 x.2
        rwa [cloneSwap_eq j hj] at h
      have hd' : IsDyck n (cloneSwap n j x.1) := by rw [cloneSwap_eq j hj]; exact hd
      have hfz : f (⟨swapWord n x.1 (cpos1 j hj) (cpos2 j hj), hd⟩ : DyckWordN n) = - f x := by
        have h := hodd x hd'
        rwa [show (⟨cloneSwap n j x.1, hd'⟩ : DyckWordN n)
          = ⟨swapWord n x.1 (cpos1 j hj) (cpos2 j hj), hd⟩ from
            Subtype.ext (cloneSwap_eq j hj x.1)] at h
      refine odd_dirichlet_mixed n j hj f hz x hxm _
        (adj_of_swapWord x _ _ hd hxm) hfz ?_
      show swapWord n x.1 (cpos1 j hj) (cpos2 j hj) (cpos1 j hj)
        ≠ swapWord n x.1 (cpos1 j hj) (cpos2 j hj) (cpos2 j hj)
      rw [swapWord_left, swapWord_right]
      exact fun h => hxm h.symm
    have hA := Finset.sum_le_sum hmix1
    have hnon := odd_dirichlet_nonmixed n j hj f hz
    have hsplit := Finset.sum_filter_add_sum_filter_not univ
      (fun x : DyckWordN n => x.1 (cpos1 j hj) = x.1 (cpos2 j hj))
      (fun x => ∑ y : DyckWordN n, if Adj n x y then (f x - f y) ^ 2 / 2 else 0)
    have hfull : ∑ x ∈ univ.filter (fun x : DyckWordN n =>
        ¬ (x.1 (cpos1 j hj) = x.1 (cpos2 j hj))), (2 + ((n : ℝ) - 2) / 2) * f x ^ 2
        = ∑ x : DyckWordN n, (2 + ((n : ℝ) - 2) / 2) * f x ^ 2 := by
      have h2 := Finset.sum_filter_add_sum_filter_not univ
        (fun x : DyckWordN n => x.1 (cpos1 j hj) = x.1 (cpos2 j hj))
        (fun x => (2 + ((n : ℝ) - 2) / 2) * f x ^ 2)
      have h3 : ∑ x ∈ univ.filter (fun x : DyckWordN n =>
          x.1 (cpos1 j hj) = x.1 (cpos2 j hj)), (2 + ((n : ℝ) - 2) / 2) * f x ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [mem_filter] at hx
        rw [hz x hx.2]
        ring
      linarith
    have hcomb : (n : ℝ) * ∑ x, f x ^ 2
        = ∑ y : DyckWordN n, ((n : ℝ) - 2) / 2 * f y ^ 2
          + ∑ x : DyckWordN n, (2 + ((n : ℝ) - 2) / 2) * f x ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith [hsplit, hnon, hA, hfull, hcomb]
  · -- the degenerate index `j = n − 1`: `cloneSwap` is the identity, so `f ≡ 0`
    have hf0 : ∀ x : DyckWordN n, f x = 0 := by
      intro x
      have hcs : cloneSwap n j x.1 = x.1 := cloneSwap_of_not j hj x.1
      have hd : IsDyck n (cloneSwap n j x.1) := by rw [hcs]; exact x.2
      have h := hodd x hd
      rw [show (⟨cloneSwap n j x.1, hd⟩ : DyckWordN n) = x from Subtype.ext hcs] at h
      linarith
    simp [hf0]

end DyckCert
