/-
Exact upper bound on the spectral gap: `gap(L_n) ≤ n` (paper Proposition
`prop:gapupper`, Appendix A).

The test function is the `±1` function `ψ = tf hn` of the clone block at
0-indexed positions `{1,2}` (`+1` on `UD`, `−1` on `DU`, `0` otherwise) from
`Dyckcert/SpectralGap/GapUpper.lean`.  We prove the exact eigenfunction identity
`(L_n ψ)(x) = n ψ(x)` for every `x`, the Rayleigh equality
`dirich n ψ = n * nrm2 n ψ`, and deduce the gap bound `≤ n`.
-/
import Dyckcert.SpectralGap.Sectors
namespace DyckCert

open Finset

section ExactHelpers

variable {n : ℕ}

/-! ## The block involution is the clone involution of block `0` -/

lemma blockSwap_eq_cloneMap (hn : 2 ≤ n) (x : DyckWordN n) :
    blockSwap hn x = cloneMap n ⟨0, by omega⟩ x := by
  apply Subtype.ext
  change swapWord n x.1 (bpos1 hn) (bpos2 hn) = cloneSwap n ⟨0, by omega⟩ x.1
  unfold cloneSwap
  rw [dif_pos (show 2 * 0 + 2 < 2 * n by omega)]
  rfl

/-- The block involution is a graph automorphism. -/
lemma adj_blockSwap_iff (hn : 2 ≤ n) (x y : DyckWordN n) :
    Adj n (blockSwap hn x) (blockSwap hn y) ↔ Adj n x y := by
  rw [blockSwap_eq_cloneMap, blockSwap_eq_cloneMap]
  exact (adj_cloneMap _ x y).symm

/-- A Dyck word never reads `DD` at 0-indexed positions `1,2`
(the height at time `3` would be `−1`). -/
lemma not_DD (hn : 2 ≤ n) (x : DyckWordN n) :
    ¬ (x.1 (bpos1 hn) = false ∧ x.1 (bpos2 hn) = false) := by
  rintro ⟨h1, h2⟩
  have h0 : 0 < 2 * n := by omega
  have hA := height_succ n x.1 0 h0
  rw [height_zero, zero_add, dyck_zero_true n x.1 x.2 h0] at hA
  have hB := height_succ n x.1 1 (by omega)
  have hC := height_succ n x.1 2 (by omega)
  have e1 : x.1 ⟨1, by omega⟩ = false := h1
  have e2 : x.1 ⟨2, by omega⟩ = false := h2
  rw [e1] at hB
  rw [e2] at hC
  have h3 := x.2.1 3 (by omega)
  norm_num at hA hB hC
  omega

/-- A mixed state is adjacent to its block swap. -/
lemma adj_blockSwap_self (hn : 2 ≤ n) (x : DyckWordN n)
    (hx : x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)) : Adj n x (blockSwap hn x) := by
  refine ⟨?_, bpos1 hn, bpos2 hn, bpos1_lt_bpos2 hn, (blockSwap_eq_step hn x).symm⟩
  intro h
  apply hx
  have h' : x.1 (bpos1 hn) = (blockSwap hn x).1 (bpos1 hn) := by rw [← h]
  rw [blockSwap_bpos1] at h'
  exact h'

/-- On a state with equal block letters the block swap is the identity. -/
lemma blockSwap_eq_self (hn : 2 ≤ n) (x : DyckWordN n)
    (hx : x.1 (bpos1 hn) = x.1 (bpos2 hn)) : blockSwap hn x = x :=
  Subtype.ext (swapWord_eq_of_eq x.1 _ _ hx)

/-! ## The later up-steps at a mixed state -/

/-- The up-steps strictly after the block (0-indexed positions `> 2`). -/
def laterUps (x : DyckWordN n) : Finset (Fin (2 * n)) :=
  univ.filter fun q => 2 < (q : ℕ) ∧ x.1 q = true

/-- If the block has exactly one up-step, exactly `n − 2` up-steps lie after it
(the forced first letter and the block's `U` account for the other two). -/
lemma card_laterUps (hn : 2 ≤ n) (x : DyckWordN n)
    (hx : x.1 (bpos1 hn) ≠ x.1 (bpos2 hn)) : (laterUps x).card = n - 2 := by
  have h0 : 0 < 2 * n := by omega
  set p0 : Fin (2 * n) := ⟨0, h0⟩ with hp0
  -- the block's up-step
  set b : Fin (2 * n) := if x.1 (bpos1 hn) = true then bpos1 hn else bpos2 hn with hb
  have hbT : x.1 b = true := by
    rw [hb]; split_ifs with h
    · exact h
    · cases h1 : x.1 (bpos1 hn) <;> cases h2 : x.1 (bpos2 hn) <;> simp_all
  have hbv : (b : ℕ) = 1 ∨ (b : ℕ) = 2 := by
    rw [hb]; split_ifs <;> simp [bpos1, bpos2]
  have hother : ∀ q : Fin (2 * n), (q : ℕ) = 1 ∨ (q : ℕ) = 2 → q ≠ b → x.1 q = false := by
    intro q hq hqb
    have hq' : q = bpos1 hn ∨ q = bpos2 hn := by
      rcases hq with hq | hq
      · left; exact Fin.ext (by simp [bpos1, hq])
      · right; exact Fin.ext (by simp [bpos2, hq])
    rw [hb] at hqb
    rcases hq' with rfl | rfl <;> split_ifs at hqb with h <;>
      cases h1 : x.1 (bpos1 hn) <;> cases h2 : x.1 (bpos2 hn) <;> simp_all
  have he : (univ.filter fun q : Fin (2 * n) => x.1 q = true)
      = insert p0 (insert b (laterUps x)) := by
    ext q
    simp only [laterUps, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hq
      by_cases hq0 : (q : ℕ) = 0
      · left; exact Fin.ext hq0
      · by_cases hqb : q = b
        · right; left; exact hqb
        · right; right
          refine ⟨?_, hq⟩
          by_contra hq2
          have hq12 : (q : ℕ) = 1 ∨ (q : ℕ) = 2 := by omega
          rw [hother q hq12 hqb] at hq
          exact absurd hq (by simp)
    · rintro (rfl | rfl | ⟨_, hq⟩)
      · exact dyck_zero_true n x.1 x.2 h0
      · exact hbT
      · exact hq
  have hc := card_true_of_isDyck x.1 x.2
  rw [he, card_insert_of_notMem, card_insert_of_notMem] at hc
  · omega
  · simp only [laterUps, mem_filter, mem_univ, true_and, not_and]
    intro h; omega
  · simp only [laterUps, mem_insert, mem_filter, mem_univ, true_and, not_or, not_and]
    refine ⟨?_, ?_⟩
    · intro h
      have := congrArg Fin.val h
      simp [hp0] at this
      omega
    · intro h; simp [hp0] at h

/-! ## The neighbours of a `UD` state reading `UU` -/

/-- The move of the block's `D` with a later `U` is a legal raising move. -/
lemma isDyck_later (hn : 2 ≤ n) (x : DyckWordN n) (h2 : x.1 (bpos2 hn) = false)
    {q : Fin (2 * n)} (hq : q ∈ laterUps x) : IsDyck n (swapWord n x.1 (bpos2 hn) q) := by
  simp only [laterUps, mem_filter, mem_univ, true_and] at hq
  exact isDyck_swap_of_lt x.1 x.2 _ _ (by rw [Fin.lt_def]; exact hq.1) h2 hq.2

lemma step_later_val (hn : 2 ≤ n) (x : DyckWordN n) (h2 : x.1 (bpos2 hn) = false)
    {q : Fin (2 * n)} (hq : q ∈ laterUps x) :
    (step n x (bpos2 hn) q).1 = swapWord n x.1 (bpos2 hn) q := by
  rw [step_eq_of_legal x _ _ (isDyck_later hn x h2 hq)]

/-- Distinct later up-steps give distinct neighbours. -/
lemma injOn_later (hn : 2 ≤ n) (x : DyckWordN n) (h2 : x.1 (bpos2 hn) = false) :
    Set.InjOn (fun q => step n x (bpos2 hn) q) (laterUps x : Set (Fin (2 * n))) := by
  intro q hq q' hq' heq
  simp only at heq
  have hq0 := hq
  have hq0' := hq'
  simp only [coe_filter, laterUps, Set.mem_setOf_eq, mem_univ, true_and] at hq0 hq0'
  by_contra hne
  have hv := congrArg (fun z : DyckWordN n => z.1 q) heq
  rw [step_later_val hn x h2 (mem_coe.mp hq), step_later_val hn x h2 (mem_coe.mp hq'),
    swapWord_right,
    swapWord_apply_of_ne n x.1 _ _ q _ hne] at hv
  · rw [h2, hq0.2] at hv; exact absurd hv (by simp)
  · intro h; rw [h] at hq0; simp [bpos2] at hq0

/-- **At a `UD` state the `UU` neighbours are exactly the `n − 2` moves of the
block's `D` with a later `U`.**  (The block's `U` cannot move to a later `D`,
since the result would read `DD`; the forced first letter cannot move.) -/
lemma zero_nbrs_eq (hn : 2 ≤ n) (x : DyckWordN n) (h1 : x.1 (bpos1 hn) = true)
    (h2 : x.1 (bpos2 hn) = false) :
    (univ.filter fun y : DyckWordN n => Adj n x y ∧ tf hn y = 0)
      = (laterUps x).image (fun q => step n x (bpos2 hn) q) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hadj, hy0⟩
    have hyeq := (tf_eq_zero_iff hn y).mp hy0
    have hyT : y.1 (bpos2 hn) = true := by
      cases hb : y.1 (bpos2 hn)
      · exact absurd ⟨hyeq.trans hb, hb⟩ (not_DD hn y)
      · rfl
    obtain ⟨q, hq, hstep⟩ := adj_eq_step_at hadj (bpos2 hn) (by rw [hyT, h2]; simp)
    rw [h2] at hq
    have hqT : x.1 q = true := by simpa using hq
    -- the move is legal, since `y ≠ x`
    have hleg : IsDyck n (swapWord n x.1 (bpos2 hn) q) := by
      by_contra hil
      rw [step_eq_of_illegal x _ _ hil] at hstep
      exact hadj.1 hstep.symm
    have hyv : y.1 = swapWord n x.1 (bpos2 hn) q := by
      rw [hstep, step_eq_of_legal x _ _ hleg]
    refine ⟨q, ?_, hstep.symm⟩
    simp only [laterUps, mem_filter, mem_univ, true_and]
    refine ⟨?_, hqT⟩
    have hq2 : (q : ℕ) ≠ 2 := by
      intro h
      have : q = bpos2 hn := Fin.ext (by simp [bpos2, h])
      rw [this, h2] at hqT; exact absurd hqT (by simp)
    have hq1 : (q : ℕ) ≠ 1 := by
      intro h
      have hqe : q = bpos1 hn := Fin.ext (by simp [bpos1, h])
      have : y.1 (bpos1 hn) = x.1 (bpos2 hn) := by rw [hyv, hqe, swapWord_right]
      rw [hyeq, hyT, h2] at this; exact absurd this (by simp)
    have hq0 : (q : ℕ) ≠ 0 := by
      intro h
      have h0 : 0 < 2 * n := by omega
      have hqe : q = ⟨0, h0⟩ := Fin.ext h
      have hy0' := dyck_zero_true n y.1 y.2 h0
      rw [hyv, ← hqe, swapWord_right, h2] at hy0'
      exact absurd hy0' (by simp)
    omega
  · rintro ⟨q, hq, rfl⟩
    have hq0 := hq
    simp only [laterUps, mem_filter, mem_univ, true_and] at hq0
    have hval := step_later_val hn x h2 hq
    have hqb2 : q ≠ bpos2 hn := by
      intro h; rw [h] at hq0; simp [bpos2] at hq0
    have hqb1 : bpos1 hn ≠ q := by
      intro h; rw [← h] at hq0; simp [bpos1] at hq0
    refine ⟨?_, ?_⟩
    · rw [step_eq_of_legal x _ _ (isDyck_later hn x h2 hq)]
      exact adj_of_swapWord x _ _ _ (by rw [h2, hq0.2]; simp)
    · apply tf_eq_zero_of_eq
      rw [hval, swapWord_left, swapWord_apply_of_ne n x.1 _ _ _ (bpos1_ne_bpos2 hn) hqb1,
        h1, hq0.2]

/-! ## The row identity `(L_n ψ)(x) = n ψ(x)` -/

/-- **Row identity at a `UD` state**: the block swap contributes `2`, the
`n − 2` `UU` neighbours contribute `1` each, all other neighbours `0`. -/
lemma row_UD (hn : 2 ≤ n) (x : DyckWordN n) (h1 : x.1 (bpos1 hn) = true)
    (h2 : x.1 (bpos2 hn) = false) :
    (∑ y, if Adj n x y then tf hn x - tf hn y else 0) = (n : ℝ) * tf hn x := by
  classical
  have hx1 : tf hn x = 1 := (tf_eq_one_iff hn x).mpr ⟨h1, h2⟩
  have hxm : x.1 (bpos1 hn) ≠ x.1 (bpos2 hn) := by rw [h1, h2]; simp
  set Z := univ.filter fun y : DyckWordN n => Adj n x y ∧ tf hn y = 0 with hZ
  have hbs : tf hn (blockSwap hn x) = -1 := by rw [tf_blockSwap, hx1]
  have key : ∀ y : DyckWordN n, (if Adj n x y then tf hn x - tf hn y else 0)
      = 2 * (if y = blockSwap hn x then (1 : ℝ) else 0) + (if y ∈ Z then (1 : ℝ) else 0) := by
    intro y
    by_cases hadj : Adj n x y
    · rw [if_pos hadj, hx1]
      rcases tf_cases hn y with hy | hy | hy
      · have hne : y ≠ blockSwap hn x := by intro h; rw [h, hbs] at hy; norm_num at hy
        have hnz : y ∉ Z := by rw [hZ, mem_filter]; intro h; rw [hy] at h; norm_num at h
        rw [if_neg hne, if_neg hnz, hy]; norm_num
      · have he : y = blockSwap hn x :=
          opp_nbr_unique hn hadj (by rw [hx1]; norm_num) (by rw [hy, hx1])
        have hnz : y ∉ Z := by rw [hZ, mem_filter]; intro h; rw [hy] at h; norm_num at h
        rw [if_pos he, if_neg hnz, hy]; norm_num
      · have hne : y ≠ blockSwap hn x := by intro h; rw [h, hbs] at hy; norm_num at hy
        have hz : y ∈ Z := by rw [hZ, mem_filter]; exact ⟨mem_univ _, hadj, hy⟩
        rw [if_neg hne, if_pos hz, hy]; norm_num
    · have hne : y ≠ blockSwap hn x := by
        intro h; rw [h] at hadj; exact hadj (adj_blockSwap_self hn x hxm)
      have hnz : y ∉ Z := by rw [hZ, mem_filter]; intro h; exact hadj h.2.1
      rw [if_neg hadj, if_neg hne, if_neg hnz]; norm_num
  have hcard : (Z.card : ℝ) = (n : ℝ) - 2 := by
    rw [hZ, zero_nbrs_eq hn x h1 h2, card_image_of_injOn (injOn_later hn x h2),
      card_laterUps hn x hxm, Nat.cast_sub hn]
    norm_num
  rw [Finset.sum_congr rfl (fun y _ => key y), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' univ (blockSwap hn x), sum_mem_boole, hcard, hx1]
  simp

/-- The row of the block-swapped state is minus the row of the state
(`τ_1` is a graph automorphism and `ψ` is odd under it). -/
lemma row_blockSwap (hn : 2 ≤ n) (x : DyckWordN n) :
    (∑ y, if Adj n (blockSwap hn x) y then tf hn (blockSwap hn x) - tf hn y else 0)
      = - ∑ y, if Adj n x y then tf hn x - tf hn y else 0 := by
  have hre := Fintype.sum_bijective (blockSwap hn) (blockSwap_involutive hn).bijective
    (fun y => if Adj n (blockSwap hn x) (blockSwap hn y) then
      tf hn (blockSwap hn x) - tf hn (blockSwap hn y) else 0)
    (fun y => if Adj n (blockSwap hn x) y then tf hn (blockSwap hn x) - tf hn y else 0)
    (fun _ => rfl)
  rw [← hre, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tf_blockSwap, tf_blockSwap]
  by_cases h : Adj n x y
  · rw [if_pos ((adj_blockSwap_iff hn x y).mpr h), if_pos h]; ring
  · rw [if_neg (fun h' => h ((adj_blockSwap_iff hn x y).mp h')), if_neg h]; ring

/-- The Dirichlet form is `⟨f, L_n f⟩` (unnormalised). -/
lemma dirich_eq_inner_lap (f : DyckWordN n → ℝ) :
    dirich n f = ∑ x, f x * ∑ y, if Adj n x y then f x - f y else 0 := by
  have h1 : ∀ x y : DyckWordN n, (if Adj n x y then (f x - f y) ^ 2 / 2 else 0)
      = (if Adj n x y then f x * (f x - f y) else 0) / 2
        + (if Adj n y x then f y * (f y - f x) else 0) / 2 := by
    intro x y
    by_cases h : Adj n x y
    · rw [if_pos h, if_pos h, if_pos (adj_symm h)]; ring
    · rw [if_neg h, if_neg h, if_neg (fun h' => h (adj_symm h'))]; ring
  have h2 : (∑ x : DyckWordN n, ∑ y : DyckWordN n,
        (if Adj n y x then f y * (f y - f x) else 0))
      = ∑ x : DyckWordN n, ∑ y : DyckWordN n, (if Adj n x y then f x * (f x - f y) else 0) :=
    Finset.sum_comm
  have h3 : ∀ x : DyckWordN n, (∑ y : DyckWordN n, (if Adj n x y then f x * (f x - f y) else 0))
      = f x * ∑ y, if Adj n x y then f x - f y else 0 := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  unfold dirich
  simp only [h1, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [h2, ← Finset.sum_congr rfl (fun x _ => h3 x)]
  ring

end ExactHelpers

/-! ## Main results -/

/-- **Eigenfunction identity** (paper Proposition `prop:gapupper`):
`L_n ψ = n ψ` pointwise, for the `±1` block function `ψ = tf hn`
(`+1` on `UD`, `−1` on `DU`, `0` on `UU` at 0-indexed positions `{1,2}`). -/
theorem gapUpper_eigen (n : ℕ) (hn : 2 ≤ n) (x : DyckWordN n) :
    (∑ y, if Adj n x y then tf hn x - tf hn y else 0) = (n : ℝ) * tf hn x := by
  by_cases heq : x.1 (bpos1 hn) = x.1 (bpos2 hn)
  · have hs := row_blockSwap hn x
    rw [blockSwap_eq_self hn x heq] at hs
    have hz : (∑ y, if Adj n x y then tf hn x - tf hn y else 0) = 0 := by linarith
    rw [hz, tf_eq_zero_of_eq hn heq, mul_zero]
  · cases h1 : x.1 (bpos1 hn)
    · have h2 : x.1 (bpos2 hn) = true := by
        cases h : x.1 (bpos2 hn) <;> simp_all
      have hs := row_blockSwap hn x
      rw [row_UD hn (blockSwap hn x) (by rw [blockSwap_bpos1, h2])
        (by rw [blockSwap_bpos2, h1]), tf_blockSwap] at hs
      linarith
    · have h2 : x.1 (bpos2 hn) = false := by
        cases h : x.1 (bpos2 hn) <;> simp_all
      exact row_UD hn x h1 h2

/-- **Rayleigh equality**: `E(ψ) = n ‖ψ‖²`. -/
theorem gapUpper_rayleigh (n : ℕ) (hn : 2 ≤ n) :
    dirich n (tf hn) = (n : ℝ) * nrm2 n (tf hn) := by
  rw [dirich_eq_inner_lap, nrm2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [gapUpper_eigen n hn x]
  ring

/-- **Exact gap upper bound** `gap(L_n) ≤ n` (paper Proposition `prop:gapupper`). -/
theorem gap_upper_exact (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : DyckWordN n → ℝ, (∑ x, f x = 0) ∧ (∃ x, f x ≠ 0) ∧
      (∑ x, ∑ y, if Adj n x y then (f x - f y) ^ 2 / 2 else 0) ≤
        (n : ℝ) * ∑ x, f x ^ 2 :=
  ⟨tf hn, sum_tf_eq_zero hn, exists_tf_ne_zero hn, le_of_eq (gapUpper_rayleigh n hn)⟩

end DyckCert
