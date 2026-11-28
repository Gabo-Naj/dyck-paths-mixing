/-
Boundary height tails (paper §`sec:height`) and the finite Donsker–Varadhan
inequality (used in paper §`sec:mlsi`, proof of Lemma `lem:twoended`).

The prefix `X` of paper §`sec:bothends` is the initial segment of the word ending
at its `s`-th up-step.  `prefLen` is its length and `bdyHeight` the height reached at
its end; the paper calls the latter `H`.
-/
import Dyckcert.TowardsUpperBound.Correlation
import Dyckcert.Setup.Toolkit
namespace DyckCert
namespace TwoEnded

open Finset

/-! ## The boundary height -/

/-- Number of up-steps among the first `t` positions. -/
def upCount (n : ℕ) (w : Fin (2 * n) → Bool) (t : ℕ) : ℕ :=
  (univ.filter fun i : Fin (2 * n) => (i : ℕ) < t ∧ w i = true).card

/-- Length of the prefix ending at the `s`-th up-step (junk `0` if there are
fewer than `s` up-steps). -/
noncomputable def prefLen (n s : ℕ) (w : Fin (2 * n) → Bool) : ℕ :=
  sInf {t : ℕ | s ≤ upCount n w t}

/-- Height at the end of the prefix through the `s`-th up-step. -/
noncomputable def bdyHeight (n s : ℕ) (w : Fin (2 * n) → Bool) : ℕ :=
  2 * s - prefLen n s w

lemma upCount_mono (n : ℕ) (w : Fin (2 * n) → Bool) {t t' : ℕ} (h : t ≤ t') :
    upCount n w t ≤ upCount n w t' := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 h, hi.2⟩

lemma upCount_le_self (n : ℕ) (w : Fin (2 * n) → Bool) (t : ℕ) :
    upCount n w t ≤ t := by
  have hsub : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < t ∧ w i = true)
      ⊆ univ.filter fun i : Fin (2 * n) => (i : ℕ) < t := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have h := Finset.card_le_card hsub
  rw [card_filter_val_lt] at h
  exact h.trans (min_le_left _ _)

lemma upCount_full (n : ℕ) (w : Fin (2 * n) → Bool) :
    upCount n w (2 * n) = (univ.filter fun i : Fin (2 * n) => w i = true).card := by
  unfold upCount
  congr 1
  ext i
  simp [i.isLt]

/-- The defining set of `prefLen` is nonempty whenever the word has at least
`s` up-steps. -/
lemma prefLen_spec (n s : ℕ) (w : Fin (2 * n) → Bool)
    (hs : s ≤ (univ.filter fun i : Fin (2 * n) => w i = true).card) :
    s ≤ upCount n w (prefLen n s w) := by
  have hne : {t : ℕ | s ≤ upCount n w t}.Nonempty := by
    refine ⟨2 * n, ?_⟩
    simp only [Set.mem_setOf_eq]
    rw [upCount_full]
    exact hs
  exact Nat.sInf_mem hne

lemma le_prefLen (n s : ℕ) (w : Fin (2 * n) → Bool)
    (hs : s ≤ (univ.filter fun i : Fin (2 * n) => w i = true).card) :
    s ≤ prefLen n s w :=
  (prefLen_spec n s w hs).trans (upCount_le_self n w _)

lemma bdyHeight_le (n s : ℕ) (w : Fin (2 * n) → Bool)
    (hs : s ≤ (univ.filter fun i : Fin (2 * n) => w i = true).card) :
    bdyHeight n s w ≤ s := by
  have h := le_prefLen n s w hs
  simp only [bdyHeight]
  omega

/-- The key reduction in the proof of Lemma `lem:height`: if the boundary height
is at least `u ≥ 1`, then the first `2s − u` positions already carry `s` up-steps. -/
lemma upCount_of_le_bdyHeight (n s u : ℕ) (w : Fin (2 * n) → Bool)
    (hs : s ≤ (univ.filter fun i : Fin (2 * n) => w i = true).card)
    (hu : 1 ≤ u) (h : u ≤ bdyHeight n s w) :
    s ≤ upCount n w (2 * s - u) := by
  have hp : prefLen n s w + u ≤ 2 * s := by
    simp only [bdyHeight] at h
    omega
  exact (prefLen_spec n s w hs).trans (upCount_mono n w (by omega))

/-! ## Counting words with a prescribed prefix up-count -/

/-- Words whose first `t` positions carry exactly `j` up-steps are counted by
choosing those `j` positions and then the rest of the word freely. -/
lemma card_fixed_prefix_le (n t j : ℕ) (ht : t ≤ 2 * n) :
    (univ.filter fun w : Fin (2 * n) → Bool => upCount n w t = j).card
      ≤ t.choose j * 2 ^ (2 * n - t) := by
  classical
  have hAcard : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < t).card = t := by
    rw [card_filter_val_lt]; omega
  have hBcard : (univ.filter fun i : Fin (2 * n) => t ≤ (i : ℕ)).card = 2 * n - t := by
    have hpm := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (2 * n)))) (fun i : Fin (2 * n) => (i : ℕ) < t)
    have hBeq : (univ.filter fun i : Fin (2 * n) => ¬ (i : ℕ) < t)
        = univ.filter fun i : Fin (2 * n) => t ≤ (i : ℕ) := by
      apply Finset.filter_congr; intro i _; simp [not_lt]
    rw [hBeq] at hpm
    have hu : (univ : Finset (Fin (2 * n))).card = 2 * n := by
      rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hbound : (((univ.filter fun i : Fin (2 * n) => (i : ℕ) < t).powersetCard j) ×ˢ
        ((univ.filter fun i : Fin (2 * n) => t ≤ (i : ℕ)).powerset)).card
      = t.choose j * 2 ^ (2 * n - t) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powerset,
      hAcard, hBcard]
  rw [← hbound]
  apply Finset.card_le_card_of_injOn
    (fun w => (univ.filter fun i : Fin (2 * n) => (i : ℕ) < t ∧ w i = true,
               univ.filter fun i : Fin (2 * n) => t ≤ (i : ℕ) ∧ w i = true))
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨-, hj⟩ := hw
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powerset]
    refine ⟨⟨?_, hj⟩, ?_⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
  · intro w1 h1 w2 h2 heq
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    simp only at e1 e2
    funext i
    by_cases hi : (i : ℕ) < t
    · have hmem := Finset.ext_iff.mp e1 i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi] at hmem
      cases hw1 : w1 i <;> cases hw2 : w2 i <;> simp [hw1, hw2] at hmem ⊢
    · have hmem := Finset.ext_iff.mp e2 i
      rw [not_lt] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi] at hmem
      cases hw1 : w1 i <;> cases hw2 : w2 i <;> simp [hw1, hw2] at hmem ⊢

/-- Tail count: if every binomial `t.choose j` with `j ≥ s` is at most `B`,
then at most `(t+1)·B·2^{2n−t}` words have `s` up-steps in the first `t`
positions. -/
lemma card_prefix_tail_le (n t s : ℕ) (ht : t ≤ 2 * n) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ j, s ≤ j → (t.choose j : ℝ) ≤ B) :
    ((univ.filter fun w : Fin (2 * n) → Bool => s ≤ upCount n w t).card : ℝ)
      ≤ ((t : ℝ) + 1) * B * 2 ^ (2 * n - t) := by
  classical
  have hmaps : ∀ w ∈ (univ.filter fun w : Fin (2 * n) → Bool => s ≤ upCount n w t),
      upCount n w t ∈ Finset.range (t + 1) := by
    intro w _
    rw [Finset.mem_range]
    have := upCount_le_self n w t
    omega
  have hfiber := Finset.card_eq_sum_card_fiberwise hmaps
  have hterm : ∀ j ∈ Finset.range (t + 1),
      (((univ.filter fun w : Fin (2 * n) → Bool => s ≤ upCount n w t).filter
        fun w => upCount n w t = j).card : ℝ) ≤ B * 2 ^ (2 * n - t) := by
    intro j _
    by_cases hjs : s ≤ j
    · have hsub : ((univ.filter fun w : Fin (2 * n) → Bool => s ≤ upCount n w t).filter
          fun w => upCount n w t = j)
          ⊆ univ.filter fun w : Fin (2 * n) → Bool => upCount n w t = j := by
        intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_univ _, hw.2⟩
      have h1 := (Finset.card_le_card hsub).trans (card_fixed_prefix_le n t j ht)
      have h2 : (((univ.filter fun w : Fin (2 * n) → Bool => s ≤ upCount n w t).filter
          fun w => upCount n w t = j).card : ℝ) ≤ (t.choose j : ℝ) * 2 ^ (2 * n - t) := by
        exact_mod_cast h1
      refine h2.trans ?_
      exact mul_le_mul_of_nonneg_right (hB j hjs) (by positivity)
    · have hempty : ((univ.filter fun w : Fin (2 * n) → Bool => s ≤ upCount n w t).filter
          fun w => upCount n w t = j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_filter, Finset.mem_filter] at hw
        exact hjs (hw.2 ▸ hw.1.2)
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  calc ((univ.filter fun w : Fin (2 * n) → Bool => s ≤ upCount n w t).card : ℝ)
      = ∑ j ∈ Finset.range (t + 1),
          (((univ.filter fun w : Fin (2 * n) → Bool => s ≤ upCount n w t).filter
            fun w => upCount n w t = j).card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast congrArg (Nat.cast (R := ℝ)) hfiber
    _ ≤ ∑ _j ∈ Finset.range (t + 1), B * 2 ^ (2 * n - t) := Finset.sum_le_sum hterm
    _ = ((t : ℝ) + 1) * B * 2 ^ (2 * n - t) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ## A sharp Gaussian bound for binomials past the middle -/

/-- One-step ratio past the middle, in sharp form:
`choose t (j+1) ≤ choose t j · exp(−(2j+1−t)/(j+1))` for `t ≤ 2j`. -/
lemma choose_succ_le_exp_sharp (t j : ℕ) (ht : t ≤ 2 * j) :
    (t.choose (j + 1) : ℝ) ≤
      (t.choose j : ℝ) * Real.exp (-((2 * (j : ℝ) + 1 - t) / ((j : ℝ) + 1))) := by
  by_cases htj : t ≤ j
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero]
    positivity
  · rw [not_le] at htj
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hcj : (j : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast htj
    have hct : (t : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast ht
    have hid : (t.choose (j + 1) : ℝ) * ((j : ℝ) + 1)
        = (t.choose j : ℝ) * ((t : ℝ) - j) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq t j)
      push_cast [Nat.cast_sub htj.le] at h
      convert h using 2
    have hfrac : ((t : ℝ) - j) / ((j : ℝ) + 1)
        ≤ Real.exp (-((2 * (j : ℝ) + 1 - t) / ((j : ℝ) + 1))) := by
      have h2 := Real.add_one_le_exp (-((2 * (j : ℝ) + 1 - t) / ((j : ℝ) + 1)))
      have h3 : -((2 * (j : ℝ) + 1 - t) / ((j : ℝ) + 1)) + 1
          = ((t : ℝ) - j) / ((j : ℝ) + 1) := by
        field_simp
        ring
      linarith [h3 ▸ h2]
    have hcalc : (t.choose (j + 1) : ℝ)
        = (t.choose j : ℝ) * (((t : ℝ) - j) / ((j : ℝ) + 1)) := by
      rw [mul_div_assoc', eq_div_iff hj1.ne']
      exact hid
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)


/-- Telescoped form of the sharp ratio bound. -/
lemma choose_add_le_exp_sum (t j₀ : ℕ) (ht : t ≤ 2 * j₀) (I : ℕ) :
    (t.choose (j₀ + I) : ℝ) ≤ (t.choose j₀ : ℝ) *
      Real.exp (-(∑ i ∈ Finset.range I,
        (2 * ((j₀ : ℝ) + i) + 1 - t) / ((j₀ : ℝ) + i + 1))) := by
  induction I with
  | zero => simp
  | succ I ih =>
    have hstep := choose_succ_le_exp_sharp t (j₀ + I) (by omega)
    have hcast : ((j₀ + I : ℕ) : ℝ) = (j₀ : ℝ) + I := by push_cast; ring
    rw [hcast] at hstep
    have h1 : (t.choose (j₀ + (I + 1)) : ℝ) ≤
        ((t.choose j₀ : ℝ) * Real.exp (-(∑ i ∈ Finset.range I,
            (2 * ((j₀ : ℝ) + i) + 1 - t) / ((j₀ : ℝ) + i + 1)))) *
          Real.exp (-((2 * ((j₀ : ℝ) + I) + 1 - t) / ((j₀ : ℝ) + I + 1))) := by
      have h2 : j₀ + (I + 1) = (j₀ + I) + 1 := by omega
      rw [h2]
      exact hstep.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
    refine h1.trans (le_of_eq ?_)
    have hsplit : -(∑ i ∈ Finset.range (I + 1),
          (2 * ((j₀ : ℝ) + i) + 1 - t) / ((j₀ : ℝ) + i + 1))
        = -(∑ i ∈ Finset.range I, (2 * ((j₀ : ℝ) + i) + 1 - t) / ((j₀ : ℝ) + i + 1))
          + -((2 * ((j₀ : ℝ) + I) + 1 - t) / ((j₀ : ℝ) + I + 1)) := by
      rw [Finset.sum_range_succ]; ring
    rw [mul_assoc, ← Real.exp_add, hsplit]

/-- `∑_{i<I} (2i+1) = I²`, over `ℝ`. -/
lemma sum_two_mul_add_one (I : ℕ) :
    ∑ i ∈ Finset.range I, (2 * (i : ℝ) + 1) = (I : ℝ) ^ 2 := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Lower bound for the telescoped exponent. -/
lemma sum_exponent_ge (t j₀ I : ℕ) (ht : t ≤ 2 * j₀) :
    (I : ℝ) ^ 2 / ((j₀ : ℝ) + I)
      ≤ ∑ i ∈ Finset.range I, (2 * ((j₀ : ℝ) + i) + 1 - t) / ((j₀ : ℝ) + i + 1) := by
  have htR : (t : ℝ) ≤ 2 * (j₀ : ℝ) := by exact_mod_cast ht
  have hrw : (I : ℝ) ^ 2 / ((j₀ : ℝ) + I)
      = ∑ i ∈ Finset.range I, (2 * (i : ℝ) + 1) / ((j₀ : ℝ) + I) := by
    rw [← Finset.sum_div, sum_two_mul_add_one]
  rw [hrw]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [Finset.mem_range] at hi
  have hiR : (i : ℝ) + 1 ≤ (I : ℝ) := by exact_mod_cast hi
  have hd2 : (0 : ℝ) < (j₀ : ℝ) + i + 1 := by positivity
  have hd1 : (0 : ℝ) < (j₀ : ℝ) + I := by
    have : (0 : ℝ) ≤ (j₀ : ℝ) := by positivity
    linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [hiR, htR, Nat.cast_nonneg (α := ℝ) j₀, Nat.cast_nonneg (α := ℝ) i]

/-- Sharp Gaussian bound past the middle: for `t ≤ 2j₀`,
`choose t (j₀+I) ≤ choose t j₀ · exp(−I²/(j₀+I))`. -/
lemma choose_add_le_exp_sharp (t j₀ I : ℕ) (ht : t ≤ 2 * j₀) :
    (t.choose (j₀ + I) : ℝ) ≤
      (t.choose j₀ : ℝ) * Real.exp (-((I : ℝ) ^ 2 / ((j₀ : ℝ) + I))) := by
  refine (choose_add_le_exp_sum t j₀ ht I).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have := sum_exponent_ge t j₀ I ht
  linarith

/-! ## The tail of the boundary height -/

/-- `x ↦ (x−a)²/x` is nondecreasing on `[a,∞)` for `a ≥ 0`. -/
lemma sq_div_mono {a x y : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxy : x ≤ y) (hx : 0 < x) :
    (x - a) ^ 2 / x ≤ (y - a) ^ 2 / y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [div_le_div_iff₀ hx hy]
  have h1 : a ^ 2 ≤ x * y := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h1)]

/-- Tail bound for arbitrary words: at most
`(2s+1)·2^{2n}·exp(−(u−1)²/(4s))` words have `s` up-steps among their first
`2s − u` positions. -/
lemma word_bdy_tail_bound (n s u : ℕ) (hu : 1 ≤ u) (hus : u ≤ s) (hsn : s ≤ n) :
    ((univ.filter fun w : Fin (2 * n) → Bool =>
        s ≤ upCount n w (2 * s - u)).card : ℝ)
      ≤ (2 * (s : ℝ) + 1) * 2 ^ (2 * n) * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) := by
  classical
  set t : ℕ := 2 * s - u with htdef
  have htu : t + u = 2 * s := by omega
  have ht2n : t ≤ 2 * n := by omega
  set j0 : ℕ := (t + 1) / 2 with hj0def
  have ht2j0 : t ≤ 2 * j0 := by omega
  have hj0s : j0 ≤ s := by omega
  have hgap : u ≤ 2 * (s - j0) + 1 := by omega
  have hs0 : 0 < s := by omega
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  have hj0R : (0 : ℝ) ≤ (j0 : ℝ) := by positivity
  have hj0sR : (j0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hj0s
  have huR : (0 : ℝ) ≤ (u : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith
  have hgapR : (u : ℝ) - 1 ≤ 2 * ((s : ℝ) - j0) := by
    have h1 : ((u : ℕ) : ℝ) ≤ 2 * ((s - j0 : ℕ) : ℝ) + 1 := by exact_mod_cast hgap
    have h2 : ((s - j0 : ℕ) : ℝ) = (s : ℝ) - (j0 : ℝ) := by
      have := Nat.cast_sub (R := ℝ) hj0s
      linarith [this]
    rw [h2] at h1
    linarith
  -- the key pointwise binomial bound
  have hB : ∀ j, s ≤ j →
      (t.choose j : ℝ) ≤ (t.choose j0 : ℝ) * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) := by
    intro j hj
    have hj0j : j0 ≤ j := le_trans hj0s hj
    have hsharp := choose_add_le_exp_sharp t j0 (j - j0) ht2j0
    rw [Nat.add_sub_cancel' hj0j] at hsharp
    have hcast : ((j - j0 : ℕ) : ℝ) = (j : ℝ) - (j0 : ℝ) := by
      have := Nat.cast_sub (R := ℝ) hj0j
      linarith [this]
    rw [hcast] at hsharp
    have hden : (j0 : ℝ) + ((j : ℝ) - (j0 : ℝ)) = (j : ℝ) := by ring
    rw [hden] at hsharp
    refine hsharp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hjR : (s : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hmono := sq_div_mono hj0R hj0sR hjR hsR
    have hstep : ((u : ℝ) - 1) ^ 2 / (4 * s) ≤ ((s : ℝ) - j0) ^ 2 / (s : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hsR]
      have hsq : ((u : ℝ) - 1) ^ 2 ≤ 4 * ((s : ℝ) - j0) ^ 2 := by
        nlinarith [hgapR, huR, mul_nonneg (sub_nonneg.mpr hgapR)
          (by linarith : (0 : ℝ) ≤ 2 * ((s : ℝ) - j0) + ((u : ℝ) - 1))]
      linarith [mul_le_mul_of_nonneg_right hsq hsR.le]
    linarith [hmono, hstep]
  have hmain := card_prefix_tail_le n t s ht2n
    ((t.choose j0 : ℝ) * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s)))) (by positivity) hB
  refine hmain.trans ?_
  have hpow : (t.choose j0 : ℝ) * 2 ^ (2 * n - t) ≤ 2 ^ (2 * n) := by
    have h1 : t.choose j0 * 2 ^ (2 * n - t) ≤ 2 ^ t * 2 ^ (2 * n - t) :=
      Nat.mul_le_mul_right _ (Nat.choose_le_two_pow t j0)
    have h2 : 2 ^ t * 2 ^ (2 * n - t) = 2 ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [h2] at h1
    exact_mod_cast h1
  have ht1 : ((t : ℝ) + 1) ≤ 2 * (s : ℝ) + 1 := by
    have : (t : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : t ≤ 2 * s)
    linarith
  have hexp : (0 : ℝ) < Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) := Real.exp_pos _
  calc ((t : ℝ) + 1) * ((t.choose j0 : ℝ) * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))))
        * 2 ^ (2 * n - t)
      = ((t : ℝ) + 1) * ((t.choose j0 : ℝ) * 2 ^ (2 * n - t))
          * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) := by ring
    _ ≤ (2 * (s : ℝ) + 1) * 2 ^ (2 * n) * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) := by
        apply mul_le_mul_of_nonneg_right _ hexp.le
        exact mul_le_mul ht1 hpow (by positivity) (by linarith)

/-- **Boundary height tail** (proof of Lemma `lem:height`, weakened constants): under the uniform
measure on Dyck words of semilength `n`,
`π(H ≥ u) ≤ 4(n+1)³·exp(−(u−1)²/(4s))`, where `H` is the height at the end of
the prefix through the `s`-th up-step. -/
theorem bdy_height_tail (n s u : ℕ) (hn : 1 ≤ n) (hu : 1 ≤ u) (hus : u ≤ s)
    (hsn : s ≤ n) :
    ((univ.filter fun x : DyckWordN n => u ≤ bdyHeight n s x.1).card : ℝ)
        / Fintype.card (DyckWordN n)
      ≤ 4 * ((n : ℝ) + 1) ^ 3 * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) := by
  classical
  have hcardpos : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  have hcardposR : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by exact_mod_cast hcardpos
  rw [div_le_iff₀ hcardposR]
  have hinj : (univ.filter fun x : DyckWordN n => u ≤ bdyHeight n s x.1).card
      ≤ (univ.filter fun w : Fin (2 * n) → Bool => s ≤ upCount n w (2 * s - u)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact upCount_of_le_bdyHeight n s u x.1
        (by rw [card_true_of_isDyck x.1 x.2]; exact hsn) hu hx
    · intro x _ y _ h
      exact Subtype.ext h
  have h1 : ((univ.filter fun x : DyckWordN n => u ≤ bdyHeight n s x.1).card : ℝ)
      ≤ (2 * (s : ℝ) + 1) * 2 ^ (2 * n) *
        Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) := by
    refine le_trans ?_ (word_bdy_tail_bound n s u hu hus hsn)
    exact_mod_cast hinj
  refine h1.trans ?_
  have hpow : (2 : ℕ) ^ (2 * n) ≤ 2 * n * ((n + 1) * Fintype.card (DyckWordN n)) := by
    have e : (2 : ℕ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
    rw [e]
    exact le_trans (Nat.four_pow_le_two_mul_self_mul_centralBinom n hn)
      (Nat.mul_le_mul (le_refl (2 * n)) (centralBinom_le_mul_card n))
  have hpowR : ((2 : ℝ)) ^ (2 * n)
      ≤ 2 * (n : ℝ) * (((n : ℝ) + 1) * Fintype.card (DyckWordN n)) := by
    exact_mod_cast hpow
  have hs1 : 2 * (s : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    have : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
    linarith
  have hA : (2 * (s : ℝ) + 1) * 2 ^ (2 * n)
      ≤ 4 * ((n : ℝ) + 1) ^ 3 * Fintype.card (DyckWordN n) := by
    calc (2 * (s : ℝ) + 1) * 2 ^ (2 * n)
        ≤ (2 * ((n : ℝ) + 1)) * (2 * (n : ℝ) * (((n : ℝ) + 1) *
            Fintype.card (DyckWordN n))) :=
          mul_le_mul hs1 hpowR (by positivity) (by positivity)
      _ = 4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) * Fintype.card (DyckWordN n) := by ring
      _ ≤ 4 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) * Fintype.card (DyckWordN n) := by
          refine mul_le_mul_of_nonneg_right ?_ hcardposR.le
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = 4 * ((n : ℝ) + 1) ^ 3 * Fintype.card (DyckWordN n) := by ring
  have hexp : (0 : ℝ) < Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) := Real.exp_pos _
  calc (2 * (s : ℝ) + 1) * 2 ^ (2 * n) * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s)))
      ≤ (4 * ((n : ℝ) + 1) ^ 3 * Fintype.card (DyckWordN n)) *
          Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) :=
        mul_le_mul_of_nonneg_right hA hexp.le
    _ = 4 * ((n : ℝ) + 1) ^ 3 * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) *
          Fintype.card (DyckWordN n) := by ring

/-! ## The exponential moment of the boundary height (paper Lemma `lem:height`) -/

/-- `E_π exp(H²/n)`, the exponential moment of paper Lemma `lem:height`. -/
noncomputable def bdyExpMoment (n s : ℕ) : ℝ :=
  (∑ x : DyckWordN n, Real.exp ((bdyHeight n s x.1 : ℝ) ^ 2 / n)) /
    Fintype.card (DyckWordN n)

/-- Summation by parts: the exponential moment sum is dominated by the sum of
the tail counts weighted by `exp(u²/n)`. -/
lemma sum_exp_bdyHeight_le (n s : ℕ) (hsn : s ≤ n) :
    ∑ x : DyckWordN n, Real.exp ((bdyHeight n s x.1 : ℝ) ^ 2 / n)
      ≤ ∑ u ∈ Finset.range (n + 1),
          ((univ.filter fun x : DyckWordN n => u ≤ bdyHeight n s x.1).card : ℝ) *
            Real.exp ((u : ℝ) ^ 2 / n) := by
  classical
  have hmaps : ∀ x ∈ (univ : Finset (DyckWordN n)),
      bdyHeight n s x.1 ∈ Finset.range (n + 1) := by
    intro x _
    rw [Finset.mem_range]
    have h := bdyHeight_le n s x.1 (by rw [card_true_of_isDyck x.1 x.2]; exact hsn)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum ?_
  intro u _
  have heq : ∑ x ∈ univ.filter (fun x : DyckWordN n => bdyHeight n s x.1 = u),
        Real.exp ((bdyHeight n s x.1 : ℝ) ^ 2 / n)
      = ∑ _x ∈ univ.filter (fun x : DyckWordN n => bdyHeight n s x.1 = u),
          Real.exp ((u : ℝ) ^ 2 / n) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [hx.2]
  rw [heq, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, le_of_eq hx.2.symm⟩

/-- The exponent gap: for `8s ≤ n` and `1 ≤ n`,
`u²/n − (u−1)²/(4s) ≤ 2`. -/
lemma exponent_gap (n s u : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (h8 : 8 * s ≤ n) :
    (u : ℝ) ^ 2 / n - ((u : ℝ) - 1) ^ 2 / (4 * s) ≤ 2 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h8R : 8 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h8
  have hstep : 2 * ((u : ℝ) - 1) ^ 2 / n ≤ ((u : ℝ) - 1) ^ 2 / (4 * s) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [sq_nonneg ((u : ℝ) - 1)]
  have hfin : (u : ℝ) ^ 2 / n - 2 * ((u : ℝ) - 1) ^ 2 / n ≤ 2 := by
    have hkey : (u : ℝ) ^ 2 / n - 2 * ((u : ℝ) - 1) ^ 2 / n
        = ((u : ℝ) ^ 2 - 2 * ((u : ℝ) - 1) ^ 2) / n := by
      ring
    rw [hkey, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ((u : ℝ) - 2)]
  linarith

/-- Every tail term in the summation-by-parts bound is at most
`4(n+1)³ e² · |DyckWordN n|`. -/
lemma bdy_term_bound (n s u : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (h8 : 8 * s ≤ n)
    (hsn : s ≤ n) :
    ((univ.filter fun x : DyckWordN n => u ≤ bdyHeight n s x.1).card : ℝ) *
        Real.exp ((u : ℝ) ^ 2 / n)
      ≤ 4 * ((n : ℝ) + 1) ^ 3 * Real.exp 2 * Fintype.card (DyckWordN n) := by
  classical
  have hcardpos : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  have hcardposR : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by exact_mod_cast hcardpos
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbig : (1 : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ 3 * Real.exp 2 := by
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) ≤ (n:ℝ)+1) 3]
  rcases Nat.eq_zero_or_pos u with rfl | hu1
  · -- `u = 0`: the filter is everything and the weight is `1`
    have hle : ((univ.filter fun x : DyckWordN n => 0 ≤ bdyHeight n s x.1).card : ℝ)
        ≤ (Fintype.card (DyckWordN n) : ℝ) := by
      have h := Finset.card_filter_le (univ : Finset (DyckWordN n))
        (fun x => 0 ≤ bdyHeight n s x.1)
      have h2 : (univ : Finset (DyckWordN n)).card = Fintype.card (DyckWordN n) :=
        Finset.card_univ
      exact_mod_cast h.trans (le_of_eq h2)
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, Real.exp_zero, mul_one]
    calc ((univ.filter fun x : DyckWordN n => 0 ≤ bdyHeight n s x.1).card : ℝ)
        ≤ (Fintype.card (DyckWordN n) : ℝ) := hle
      _ ≤ 4 * ((n : ℝ) + 1) ^ 3 * Real.exp 2 * Fintype.card (DyckWordN n) := by
          nlinarith [hcardposR, hbig]
  · rcases Nat.lt_or_ge u (s + 1) with hus | hus
    · -- main regime `1 ≤ u ≤ s`
      have htail := bdy_height_tail n s u hn hu1 (by omega) hsn
      rw [div_le_iff₀ hcardposR] at htail
      have hexpmul : Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) * Real.exp ((u : ℝ) ^ 2 / n)
          ≤ Real.exp 2 := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [exponent_gap n s u hn hs h8])
      calc ((univ.filter fun x : DyckWordN n => u ≤ bdyHeight n s x.1).card : ℝ) *
              Real.exp ((u : ℝ) ^ 2 / n)
          ≤ (4 * ((n : ℝ) + 1) ^ 3 * Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) *
              Fintype.card (DyckWordN n)) * Real.exp ((u : ℝ) ^ 2 / n) :=
            mul_le_mul_of_nonneg_right htail (Real.exp_pos _).le
        _ = 4 * ((n : ℝ) + 1) ^ 3 * Fintype.card (DyckWordN n) *
              (Real.exp (-(((u : ℝ) - 1) ^ 2 / (4 * s))) * Real.exp ((u : ℝ) ^ 2 / n)) := by
            ring
        _ ≤ 4 * ((n : ℝ) + 1) ^ 3 * Fintype.card (DyckWordN n) * Real.exp 2 := by
            refine mul_le_mul_of_nonneg_left hexpmul (by positivity)
        _ = 4 * ((n : ℝ) + 1) ^ 3 * Real.exp 2 * Fintype.card (DyckWordN n) := by ring
    · -- `u > s`: the event is empty since `H ≤ s`
      have hempty : (univ.filter fun x : DyckWordN n => u ≤ bdyHeight n s x.1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_filter] at hx
        have h := bdyHeight_le n s x.1 (by rw [card_true_of_isDyck x.1 x.2]; exact hsn)
        omega
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity

lemma bdyExpMoment_pos (n s : ℕ) : 0 < bdyExpMoment n s := by
  have hcardpos : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  have hcardposR : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by exact_mod_cast hcardpos
  have hne : (univ : Finset (DyckWordN n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]; exact hcardpos
  refine div_pos (Finset.sum_pos (fun x _ => Real.exp_pos _) hne) hcardposR

/-- **Exponential moment of the boundary height** (paper Lemma `lem:height`, weakened
constants): for `1 ≤ s` and `8s ≤ n`, `E_π exp(H²/n) ≤ 4e²(n+1)⁴`. -/
theorem bdyExpMoment_le (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (h8 : 8 * s ≤ n) :
    bdyExpMoment n s ≤ 4 * Real.exp 2 * ((n : ℝ) + 1) ^ 4 := by
  classical
  have hsn : s ≤ n := by omega
  have hcardpos : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  have hcardposR : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by exact_mod_cast hcardpos
  rw [bdyExpMoment, div_le_iff₀ hcardposR]
  refine (sum_exp_bdyHeight_le n s hsn).trans ?_
  calc ∑ u ∈ Finset.range (n + 1),
          ((univ.filter fun x : DyckWordN n => u ≤ bdyHeight n s x.1).card : ℝ) *
            Real.exp ((u : ℝ) ^ 2 / n)
      ≤ ∑ _u ∈ Finset.range (n + 1),
          4 * ((n : ℝ) + 1) ^ 3 * Real.exp 2 * Fintype.card (DyckWordN n) :=
        Finset.sum_le_sum fun u _ => bdy_term_bound n s u hn hs h8 hsn
    _ = 4 * Real.exp 2 * ((n : ℝ) + 1) ^ 4 * Fintype.card (DyckWordN n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- Log form with an explicit absolute constant: `log E_π exp(H²/n) ≤ 8 log(en)`. -/
theorem log_bdyExpMoment_le (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (h8 : 8 * s ≤ n) :
    Real.log (bdyExpMoment n s) ≤ 8 * Real.log (Real.exp 1 * n) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hstep := Real.log_le_log (bdyExpMoment_pos n s) (bdyExpMoment_le n s hn hs h8)
  refine hstep.trans ?_
  have hval : Real.log (4 * Real.exp 2 * ((n : ℝ) + 1) ^ 4)
      = 2 * Real.log 2 + 2 + 4 * Real.log ((n : ℝ) + 1) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
      (Real.exp_ne_zero 2), Real.log_exp, Real.log_pow]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [h4]
    push_cast
    ring
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log (n : ℝ) := by
    rw [← Real.log_mul (by norm_num) hn0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hen : Real.log (Real.exp 1 * (n : ℝ)) = 1 + Real.log (n : ℝ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) hn0.ne', Real.log_exp]
  rw [hval, hen]
  linarith

/-! ## The finite Donsker–Varadhan / Gibbs variational inequality -/

/-- Pointwise form of the variational inequality: for `a, Z > 0`,
`a·p − a·log a − a·log Z ≤ e^p/Z − a`. -/
private lemma dv_pointwise {a Z : ℝ} (ha : 0 < a) (hZ : 0 < Z) (p : ℝ) :
    a * p - a * Real.log a - a * Real.log Z ≤ Real.exp p / Z - a := by
  have ht : (0 : ℝ) < Real.exp p / (a * Z) := by positivity
  have h := Real.log_le_sub_one_of_pos ht
  rw [Real.log_div (Real.exp_ne_zero p) (by positivity), Real.log_exp,
    Real.log_mul ha.ne' hZ.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have h3 : a * (Real.exp p / (a * Z) - 1) = Real.exp p / Z - a := by
    field_simp
  have h4 : a * (p - (Real.log a + Real.log Z))
      = a * p - a * Real.log a - a * Real.log Z := by ring
  rw [h3] at h2
  linarith [h2, h4]

/-- **Donsker–Varadhan, finite form.**  For a strictly positive density `f`
with respect to the uniform measure on a nonempty finite type (normalised so
that its average is `1`), and any `φ`,
`E_{fμ} φ ≤ E_μ (f log f) + log E_μ e^φ`. -/
theorem donsker_varadhan {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (f φ : α → ℝ) (hf : ∀ x, 0 < f x)
    (hnorm : (∑ x, f x) / (Fintype.card α : ℝ) = 1) :
    (∑ x, f x * φ x) / (Fintype.card α : ℝ)
      ≤ (∑ x, f x * Real.log (f x)) / (Fintype.card α : ℝ)
        + Real.log ((∑ x, Real.exp (φ x)) / (Fintype.card α : ℝ)) := by
  classical
  have hM : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  set M : ℝ := (Fintype.card α : ℝ) with hMdef
  set Z : ℝ := (∑ x, Real.exp (φ x)) / M with hZdef
  have hEsum : (0 : ℝ) < ∑ x, Real.exp (φ x) :=
    Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ : (0 : ℝ) < Z := div_pos hEsum hM
  have hfsum : (∑ x, f x) = M := by
    field_simp at hnorm
    linarith
  have hEZ : (∑ x, Real.exp (φ x)) = M * Z := by
    rw [hZdef]; field_simp
  have hpt : ∀ x ∈ (univ : Finset α),
      f x * φ x - f x * Real.log (f x) - f x * Real.log Z
        ≤ Real.exp (φ x) / Z - f x := fun x _ => dv_pointwise (hf x) hZ (φ x)
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, hEZ, hfsum] at hsum
  have hcancel : M * Z / Z = M := by field_simp
  rw [hcancel] at hsum
  -- `hsum : ∑ f φ − ∑ f log f − M · log Z ≤ M − M`
  rw [div_add' _ _ _ hM.ne', div_le_div_iff_of_pos_right hM]
  linarith [hsum]

/-- Donsker–Varadhan in the `avgOn`/`ent` language of `Setup/Toolkit.lean`. -/
theorem donsker_varadhan_ent (n : ℕ) (f φ : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x)
    (hnorm : avgOn n univ f = 1) :
    avgOn n univ (fun x => f x * φ x)
      ≤ ent n f + Real.log (avgOn n univ (fun x => Real.exp (φ x))) := by
  classical
  have hcardpos : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  have hne : Nonempty (DyckWordN n) := Fintype.card_pos_iff.mp hcardpos
  have hcard : ((univ : Finset (DyckWordN n)).card : ℝ) = (Fintype.card (DyckWordN n) : ℝ) := by
    rw [Finset.card_univ]
  have hent : ent n f = avgOn n univ (fun x => f x * Real.log (f x)) := by
    rw [ent, entOn, hnorm, Real.log_one]
    ring
  rw [hent]
  simp only [avgOn, hcard]
  simp only [avgOn, hcard] at hnorm
  exact donsker_varadhan f φ hf hnorm

/-! ## Conditional averages: tower property and the entropy identity -/

/-- Entropy on a finset is nonnegative (Jensen), via `entOn_subset` with `S = ∅`. -/
lemma entOn_nonneg (n : ℕ) (A : Finset (DyckWordN n)) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ entOn n A f := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [entOn, avgOn]
  · have h := entOn_subset n ∅ A (Finset.empty_subset A) f hf
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul] at h
    have hd : (0 : ℝ) < A.card := by exact_mod_cast A.card_pos.mpr hA
    nlinarith [h, hd]

/-- Fiberwise decomposition of a sum over `DyckWordN n` along a key. -/
private lemma sum_by_key {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (F : DyckWordN n → ℝ) :
    ∑ x : DyckWordN n, F x
      = ∑ k ∈ univ.image key, ∑ x ∈ univ.filter (fun y => key y = k), F x := by
  refine (Finset.sum_fiberwise_of_maps_to (fun x _ => ?_) F).symm
  exact Finset.mem_image_of_mem key (Finset.mem_univ x)

/-- On the fiber over `k`, `condAvg` is the constant `avgOn` of that fiber. -/
private lemma condAvg_on_fiber {κ : Type*} [DecidableEq κ] (n : ℕ)
    (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) {k : κ} {x : DyckWordN n}
    (hx : key x = k) :
    condAvg n key f x = avgOn n (univ.filter fun y => key y = k) f := by
  simp only [condAvg, hx]

/-- Fiber cardinalities are positive on the image of the key. -/
private lemma fiber_card_pos {κ : Type*} [DecidableEq κ] (n : ℕ)
    (key : DyckWordN n → κ) {k : κ} (hk : k ∈ (univ : Finset (DyckWordN n)).image key) :
    (0 : ℝ) < ((univ.filter fun y => key y = k).card : ℝ) := by
  rw [Finset.mem_image] at hk
  obtain ⟨x, -, hx⟩ := hk
  have hne : (univ.filter fun y => key y = k).Nonempty :=
    ⟨x, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ x, hx⟩⟩
  exact_mod_cast Finset.card_pos.mpr hne

/-- **Tower property**: conditioning preserves the total mass. -/
lemma sum_condAvg {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) :
    ∑ x, condAvg n key f x = ∑ x, f x := by
  classical
  rw [sum_by_key n key (condAvg n key f), sum_by_key n key f]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpos := fiber_card_pos n key hk
  have hconst : ∀ x ∈ univ.filter (fun y => key y = k),
      condAvg n key f x = avgOn n (univ.filter fun y => key y = k) f := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact condAvg_on_fiber n key f hx.2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, avgOn]
  field_simp

/-- **Entropy identity**: `Σ g log g = Σ f log g` for `g = E[f | key]`. -/
lemma sum_condAvg_log {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) :
    ∑ x, condAvg n key f x * Real.log (condAvg n key f x)
      = ∑ x, f x * Real.log (condAvg n key f x) := by
  classical
  rw [sum_by_key n key (fun x => condAvg n key f x * Real.log (condAvg n key f x)),
    sum_by_key n key (fun x => f x * Real.log (condAvg n key f x))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpos := fiber_card_pos n key hk
  have hconst : ∀ x ∈ univ.filter (fun y => key y = k),
      condAvg n key f x = avgOn n (univ.filter fun y => key y = k) f := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact condAvg_on_fiber n key f hx.2
  have hne : ((univ.filter fun y => key y = k).card : ℝ) ≠ 0 := hpos.ne'
  have e1 : ∑ x ∈ univ.filter (fun y => key y = k),
        condAvg n key f x * Real.log (condAvg n key f x)
      = ∑ _x ∈ univ.filter (fun y => key y = k),
        avgOn n (univ.filter fun y => key y = k) f *
          Real.log (avgOn n (univ.filter fun y => key y = k) f) :=
    Finset.sum_congr rfl fun x hx => by rw [hconst x hx]
  have e2 : ∑ x ∈ univ.filter (fun y => key y = k),
        f x * Real.log (condAvg n key f x)
      = ∑ x ∈ univ.filter (fun y => key y = k),
        f x * Real.log (avgOn n (univ.filter fun y => key y = k) f) :=
    Finset.sum_congr rfl fun x hx => by rw [hconst x hx]
  rw [e1, e2, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  set L := Real.log (avgOn n (univ.filter fun y => key y = k) f) with hL
  rw [avgOn]
  field_simp

private lemma univ_card_pos (n : ℕ) :
    (0 : ℝ) < ((univ : Finset (DyckWordN n)).card : ℝ) := by
  have hcardpos : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  rw [Finset.card_univ]
  exact_mod_cast hcardpos

/-- `H_X = E_μ log(dμ_X/dπ_X)`: the entropy of the conditional average is the
`f`-average of its logarithm. -/
lemma ent_condAvg_eq {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (hnorm : avgOn n univ f = 1) :
    ent n (condAvg n key f)
      = avgOn n univ (fun x => f x * Real.log (condAvg n key f x)) := by
  classical
  have havg : avgOn n univ (condAvg n key f) = 1 := by
    simp only [avgOn] at hnorm ⊢
    rw [sum_condAvg]
    exact hnorm
  simp only [ent, entOn, havg, Real.log_one, mul_zero, sub_zero]
  simp only [avgOn]
  rw [sum_condAvg_log]

/-- **Data processing / conditioning decreases entropy**:
`KL(μ_key ‖ π_key) ≤ H(f)`. -/
lemma ent_condAvg_le {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ent n (condAvg n key f) ≤ ent n f := by
  classical
  have hM := univ_card_pos n
  have havg : avgOn n univ (condAvg n key f) = avgOn n univ f := by
    simp only [avgOn, sum_condAvg]
  have key1 : ∑ x, condAvg n key f x * Real.log (condAvg n key f x)
      ≤ ∑ x, f x * Real.log (f x) := by
    rw [sum_by_key n key (fun x => condAvg n key f x * Real.log (condAvg n key f x)),
      sum_by_key n key (fun x => f x * Real.log (f x))]
    refine Finset.sum_le_sum fun k hk => ?_
    have hpos := fiber_card_pos n key hk
    have hconst : ∀ x ∈ univ.filter (fun y => key y = k),
        condAvg n key f x = avgOn n (univ.filter fun y => key y = k) f := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact condAvg_on_fiber n key f hx.2
    have e1 : ∑ x ∈ univ.filter (fun y => key y = k),
          condAvg n key f x * Real.log (condAvg n key f x)
        = ((univ.filter fun y => key y = k).card : ℝ) *
            (avgOn n (univ.filter fun y => key y = k) f *
              Real.log (avgOn n (univ.filter fun y => key y = k) f)) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [hconst x hx] :
        ∀ x ∈ univ.filter (fun y => key y = k),
          condAvg n key f x * Real.log (condAvg n key f x)
            = avgOn n (univ.filter fun y => key y = k) f *
              Real.log (avgOn n (univ.filter fun y => key y = k) f)),
        Finset.sum_const, nsmul_eq_mul]
    rw [e1]
    have hent := entOn_nonneg n (univ.filter fun y => key y = k) f hf
    simp only [entOn, avgOn] at hent
    rw [← sub_nonneg]
    simp only [avgOn]
    have hexp : ∑ x ∈ univ.filter (fun y => key y = k), f x * Real.log (f x)
          - ((univ.filter fun y => key y = k).card : ℝ) *
            ((∑ x ∈ univ.filter (fun y => key y = k), f x) /
              ((univ.filter fun y => key y = k).card : ℝ) *
              Real.log ((∑ x ∈ univ.filter (fun y => key y = k), f x) /
                ((univ.filter fun y => key y = k).card : ℝ)))
        = ((univ.filter fun y => key y = k).card : ℝ) *
            ((∑ x ∈ univ.filter (fun y => key y = k), f x * Real.log (f x)) /
              ((univ.filter fun y => key y = k).card : ℝ)
              - (∑ x ∈ univ.filter (fun y => key y = k), f x) /
                ((univ.filter fun y => key y = k).card : ℝ) *
                Real.log ((∑ x ∈ univ.filter (fun y => key y = k), f x) /
                  ((univ.filter fun y => key y = k).card : ℝ))) := by
      field_simp
    rw [hexp]
    exact mul_nonneg hpos.le hent
  simp only [ent, entOn, avgOn, sum_condAvg]
  have hsub : (∑ x, condAvg n key f x * Real.log (condAvg n key f x)) /
      ((univ : Finset (DyckWordN n)).card : ℝ)
      ≤ (∑ x, f x * Real.log (f x)) / ((univ : Finset (DyckWordN n)).card : ℝ) := by
    rw [div_le_div_iff_of_pos_right hM]
    exact key1
  linarith

/-! ## Marginals of a key, and the correlation ratio -/

/-- `f`-mass of the fiber of `key` over `k` (so `μ_key(k) = keyMass/|Ω|`). -/
noncomputable def keyMass {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (k : κ) : ℝ :=
  ∑ y ∈ univ.filter (fun y => key y = k), f y

/-- Cardinality of the fiber of `key` over `k` (so `π_key(k) = keyCard/|Ω|`). -/
def keyCard {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ) (k : κ) : ℕ :=
  (univ.filter fun y => key y = k).card

lemma keyCard_pos {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (x : DyckWordN n) : 0 < keyCard n key (key x) :=
  Finset.card_pos.mpr ⟨x, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ x, rfl⟩⟩

lemma keyMass_pos {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) (x : DyckWordN n) :
    0 < keyMass n key f (key x) :=
  Finset.sum_pos (fun y _ => hf y)
    ⟨x, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ x, rfl⟩⟩

lemma condAvg_eq_div {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    condAvg n key f x = keyMass n key f (key x) / (keyCard n key (key x) : ℝ) := rfl

lemma condAvg_pos {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) (x : DyckWordN n) :
    0 < condAvg n key f x := by
  rw [condAvg_eq_div]
  have h := keyCard_pos n key x
  have hc : (0 : ℝ) < (keyCard n key (key x) : ℝ) := by exact_mod_cast h
  exact div_pos (keyMass_pos n key f hf x) hc

/-- `log R(X,Y)`, the logarithm of the correlation ratio
`π_{XY}/(π_X ⊗ π_Y)` evaluated at the pair of keys of `x`. -/
noncomputable def logCorr {κ ρ : Type*} [DecidableEq κ] [DecidableEq ρ] (n : ℕ)
    (keyX : DyckWordN n → κ) (keyY : DyckWordN n → ρ) (x : DyckWordN n) : ℝ :=
  Real.log (((Fintype.card (DyckWordN n) : ℝ) *
      (keyCard n (fun y => (keyX y, keyY y)) (keyX x, keyY x) : ℝ)) /
    ((keyCard n keyX (keyX x) : ℝ) * (keyCard n keyY (keyY x) : ℝ)))

/-- Pointwise: `log g_X + log g_Y − log g_{XY} − log R = log(μ_X μ_Y/μ_{XY})`. -/
lemma logCorr_pointwise {κ ρ : Type*} [DecidableEq κ] [DecidableEq ρ] (n : ℕ)
    (keyX : DyckWordN n → κ) (keyY : DyckWordN n → ρ) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 < f x) (x : DyckWordN n) :
    Real.log (condAvg n keyX f x) + Real.log (condAvg n keyY f x)
        - Real.log (condAvg n (fun y => (keyX y, keyY y)) f x) - logCorr n keyX keyY x
      = Real.log (keyMass n keyX f (keyX x) * keyMass n keyY f (keyY x) /
          ((Fintype.card (DyckWordN n) : ℝ) *
            keyMass n (fun y => (keyX y, keyY y)) f (keyX x, keyY x))) := by
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    simpa [Finset.card_univ] using univ_card_pos n
  have hNX : (0 : ℝ) < (keyCard n keyX (keyX x) : ℝ) := by
    exact_mod_cast keyCard_pos n keyX x
  have hNY : (0 : ℝ) < (keyCard n keyY (keyY x) : ℝ) := by
    exact_mod_cast keyCard_pos n keyY x
  have hNXY : (0 : ℝ) <
      (keyCard n (fun y => (keyX y, keyY y)) (keyX x, keyY x) : ℝ) := by
    exact_mod_cast keyCard_pos n (fun y => (keyX y, keyY y)) x
  have hSX := keyMass_pos n keyX f hf x
  have hSY := keyMass_pos n keyY f hf x
  have hSXY := keyMass_pos n (fun y => (keyX y, keyY y)) f hf x
  rw [condAvg_eq_div, condAvg_eq_div, condAvg_eq_div, logCorr,
    Real.log_div hSX.ne' hNX.ne', Real.log_div hSY.ne' hNY.ne',
    Real.log_div hSXY.ne' hNXY.ne',
    Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul hM.ne' hNXY.ne', Real.log_mul hNX.ne' hNY.ne',
    Real.log_mul hSX.ne' hSY.ne', Real.log_mul hM.ne' hSXY.ne']
  ring

lemma keyMass_nonneg {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 ≤ f x) (k : κ) : 0 ≤ keyMass n key f k :=
  Finset.sum_nonneg fun y _ => hf y

lemma keyMass_pos_of_mem {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) {k : κ}
    (hk : k ∈ (univ : Finset (DyckWordN n)).image key) : 0 < keyMass n key f k := by
  rw [Finset.mem_image] at hk
  obtain ⟨x, -, hx⟩ := hk
  subst hx
  exact keyMass_pos n key f hf x

/-- The key masses sum to the total mass. -/
lemma sum_keyMass {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) :
    ∑ k ∈ univ.image key, keyMass n key f k = ∑ x, f x := by
  simp only [keyMass]
  exact (sum_by_key n key f).symm

/-- Collapsing the `μ_X μ_Y/μ_{XY}` average over the joint fibers. -/
private lemma sum_f_mul_ratio {κ ρ : Type*} [DecidableEq κ] [DecidableEq ρ] (n : ℕ)
    (keyX : DyckWordN n → κ) (keyY : DyckWordN n → ρ) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 < f x) :
    ∑ x, f x * (keyMass n keyX f (keyX x) * keyMass n keyY f (keyY x) /
        ((Fintype.card (DyckWordN n) : ℝ) *
          keyMass n (fun y => (keyX y, keyY y)) f (keyX x, keyY x)))
      = ∑ c ∈ univ.image (fun y => (keyX y, keyY y)),
          keyMass n keyX f c.1 * keyMass n keyY f c.2 /
            (Fintype.card (DyckWordN n) : ℝ) := by
  classical
  rw [sum_by_key n (fun y => (keyX y, keyY y))
    (fun x => f x * (keyMass n keyX f (keyX x) * keyMass n keyY f (keyY x) /
      ((Fintype.card (DyckWordN n) : ℝ) *
        keyMass n (fun y => (keyX y, keyY y)) f (keyX x, keyY x))))]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hSXY : 0 < keyMass n (fun y => (keyX y, keyY y)) f c :=
    keyMass_pos_of_mem n (fun y => (keyX y, keyY y)) f hf hc
  have hconst : ∀ x ∈ univ.filter (fun y => (keyX y, keyY y) = c),
      f x * (keyMass n keyX f (keyX x) * keyMass n keyY f (keyY x) /
          ((Fintype.card (DyckWordN n) : ℝ) *
            keyMass n (fun y => (keyX y, keyY y)) f (keyX x, keyY x)))
        = f x * (keyMass n keyX f c.1 * keyMass n keyY f c.2 /
          ((Fintype.card (DyckWordN n) : ℝ) *
            keyMass n (fun y => (keyX y, keyY y)) f c)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have h1 : keyX x = c.1 := congrArg Prod.fst hx.2
    have h2 : keyY x = c.2 := congrArg Prod.snd hx.2
    rw [h1, h2, Prod.mk.eta]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  have hfib : ∑ x ∈ univ.filter (fun y => (keyX y, keyY y) = c), f x
      = keyMass n (fun y => (keyX y, keyY y)) f c := rfl
  rw [hfib]
  field_simp

/-- Realized key pairs are a subset of the product of the marginal key sets, so
the collapsed sum is at most the product of the total masses. -/
private lemma sum_ratio_le {κ ρ : Type*} [DecidableEq κ] [DecidableEq ρ] (n : ℕ)
    (keyX : DyckWordN n → κ) (keyY : DyckWordN n → ρ) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ c ∈ univ.image (fun y => (keyX y, keyY y)),
        keyMass n keyX f c.1 * keyMass n keyY f c.2 / (Fintype.card (DyckWordN n) : ℝ)
      ≤ (∑ x, f x) * (∑ x, f x) / (Fintype.card (DyckWordN n) : ℝ) := by
  classical
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    simpa [Finset.card_univ] using univ_card_pos n
  have hsub : univ.image (fun y => (keyX y, keyY y))
      ⊆ (univ.image keyX) ×ˢ (univ.image keyY) := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨x, -, hx⟩ := hc
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rw [← congrArg Prod.fst hx]
      exact Finset.mem_image_of_mem keyX (Finset.mem_univ x)
    · rw [← congrArg Prod.snd hx]
      exact Finset.mem_image_of_mem keyY (Finset.mem_univ x)
  have hstep := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun c _ _ => div_nonneg (mul_nonneg (keyMass_nonneg n keyX f hf c.1)
      (keyMass_nonneg n keyY f hf c.2)) hM.le)
  refine hstep.trans (le_of_eq ?_)
  rw [Finset.sum_product]
  have h1 : ∀ a ∈ univ.image keyX,
      ∑ b ∈ univ.image keyY,
        keyMass n keyX f a * keyMass n keyY f b / (Fintype.card (DyckWordN n) : ℝ)
      = keyMass n keyX f a * (∑ b ∈ univ.image keyY, keyMass n keyY f b) /
          (Fintype.card (DyckWordN n) : ℝ) := by
    intro a _
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Finset.sum_mul, sum_keyMass,
    sum_keyMass]

/-- **Assembly step of paper Lemma `lem:twoended`** (eq. `eq:assembly`), i.e. nonnegativity
of the mutual information written in the density language:
`H_X + H_Y ≤ KL(μ_XY ‖ π_XY) + E_μ log R(X,Y)`. -/
theorem twoEnded_assembly {κ ρ : Type*} [DecidableEq κ] [DecidableEq ρ] (n : ℕ)
    (keyX : DyckWordN n → κ) (keyY : DyckWordN n → ρ) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 < f x) (hnorm : avgOn n univ f = 1) :
    ent n (condAvg n keyX f) + ent n (condAvg n keyY f)
      ≤ ent n (condAvg n (fun y => (keyX y, keyY y)) f)
        + avgOn n univ (fun x => f x * logCorr n keyX keyY x) := by
  classical
  have hMne : ((univ : Finset (DyckWordN n)).card : ℝ) ≠ 0 := (univ_card_pos n).ne'
  have hcard : ((univ : Finset (DyckWordN n)).card : ℝ)
      = (Fintype.card (DyckWordN n) : ℝ) := by rw [Finset.card_univ]
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    rw [← hcard]; exact univ_card_pos n
  have hfsum : ∑ x, f x = (Fintype.card (DyckWordN n) : ℝ) := by
    simp only [avgOn] at hnorm
    rw [div_eq_one_iff_eq hMne] at hnorm
    rw [hnorm, hcard]
  -- pointwise `log t ≤ t − 1`
  have hpt : ∀ x : DyckWordN n, f x * (Real.log (condAvg n keyX f x)
      + Real.log (condAvg n keyY f x)
      - Real.log (condAvg n (fun y => (keyX y, keyY y)) f x)
      - logCorr n keyX keyY x)
      ≤ f x * (keyMass n keyX f (keyX x) * keyMass n keyY f (keyY x) /
          ((Fintype.card (DyckWordN n) : ℝ) *
            keyMass n (fun y => (keyX y, keyY y)) f (keyX x, keyY x)) - 1) := by
    intro x
    rw [logCorr_pointwise n keyX keyY f hf x]
    refine mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ?_) (hf x).le
    exact div_pos (mul_pos (keyMass_pos n keyX f hf x) (keyMass_pos n keyY f hf x))
      (mul_pos hM (keyMass_pos n (fun y => (keyX y, keyY y)) f hf x))
  have hle : ∑ c ∈ univ.image (fun y => (keyX y, keyY y)),
        keyMass n keyX f c.1 * keyMass n keyY f c.2 / (Fintype.card (DyckWordN n) : ℝ)
      ≤ (Fintype.card (DyckWordN n) : ℝ) := by
    have h := sum_ratio_le n keyX keyY f (fun x => (hf x).le)
    rw [hfsum] at h
    have hEq : (Fintype.card (DyckWordN n) : ℝ) * (Fintype.card (DyckWordN n) : ℝ) /
        (Fintype.card (DyckWordN n) : ℝ) = (Fintype.card (DyckWordN n) : ℝ) := by
      field_simp
    rw [hEq] at h
    exact h
  have hRHS : ∑ x, f x * (keyMass n keyX f (keyX x) * keyMass n keyY f (keyY x) /
        ((Fintype.card (DyckWordN n) : ℝ) *
          keyMass n (fun y => (keyX y, keyY y)) f (keyX x, keyY x)) - 1) ≤ 0 := by
    have e : ∑ x, f x * (keyMass n keyX f (keyX x) * keyMass n keyY f (keyY x) /
          ((Fintype.card (DyckWordN n) : ℝ) *
            keyMass n (fun y => (keyX y, keyY y)) f (keyX x, keyY x)) - 1)
        = (∑ x, f x * (keyMass n keyX f (keyX x) * keyMass n keyY f (keyY x) /
            ((Fintype.card (DyckWordN n) : ℝ) *
              keyMass n (fun y => (keyX y, keyY y)) f (keyX x, keyY x))))
          - ∑ x, f x := by
      simp only [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib]
    rw [e, sum_f_mul_ratio n keyX keyY f hf, hfsum]
    linarith [hle]
  have hstep1 : (∑ x, f x * Real.log (condAvg n keyX f x))
      + (∑ x, f x * Real.log (condAvg n keyY f x))
      - (∑ x, f x * Real.log (condAvg n (fun y => (keyX y, keyY y)) f x))
      - (∑ x, f x * logCorr n keyX keyY x)
      = ∑ x, f x * (Real.log (condAvg n keyX f x) + Real.log (condAvg n keyY f x)
          - Real.log (condAvg n (fun y => (keyX y, keyY y)) f x)
          - logCorr n keyX keyY x) := by
    simp only [mul_add, mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hfinal : (∑ x, f x * Real.log (condAvg n keyX f x))
      + (∑ x, f x * Real.log (condAvg n keyY f x))
      - (∑ x, f x * Real.log (condAvg n (fun y => (keyX y, keyY y)) f x))
      - (∑ x, f x * logCorr n keyX keyY x) ≤ 0 := by
    rw [hstep1]
    exact (Finset.sum_le_sum
      (fun x (_ : x ∈ (univ : Finset (DyckWordN n))) => hpt x)).trans hRHS
  rw [ent_condAvg_eq n keyX f hnorm, ent_condAvg_eq n keyY f hnorm,
    ent_condAvg_eq n (fun y => (keyX y, keyY y)) f hnorm]
  simp only [avgOn]
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right (univ_card_pos n)]
  linarith [hfinal]

/-- Against a key-measurable observable, `f` and `E[f | key]` give the same
average. -/
lemma sum_measurable_mul {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f φ : DyckWordN n → ℝ) (hφ : ∀ x y, key x = key y → φ x = φ y) :
    ∑ x, f x * φ x = ∑ x, condAvg n key f x * φ x := by
  classical
  rw [sum_by_key n key (fun x => f x * φ x),
    sum_by_key n key (fun x => condAvg n key f x * φ x)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpos := fiber_card_pos n key hk
  rw [Finset.mem_image] at hk
  obtain ⟨x₀, -, hx₀⟩ := hk
  have hconstφ : ∀ x ∈ univ.filter (fun y => key y = k), φ x = φ x₀ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact hφ x x₀ (by rw [hx.2, hx₀])
  have e1 : ∑ x ∈ univ.filter (fun y => key y = k), f x * φ x
      = (∑ x ∈ univ.filter (fun y => key y = k), f x) * φ x₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [hconstφ x hx]
  have e2 : ∑ x ∈ univ.filter (fun y => key y = k), condAvg n key f x * φ x
      = ((univ.filter fun y => key y = k).card : ℝ) *
          (avgOn n (univ.filter fun y => key y = k) f * φ x₀) := by
    have hstep : ∀ x ∈ univ.filter (fun y => key y = k),
        condAvg n key f x * φ x
          = avgOn n (univ.filter fun y => key y = k) f * φ x₀ := by
      intro x hx
      have hx2 : key x = k := by rw [Finset.mem_filter] at hx; exact hx.2
      rw [hconstφ x hx, condAvg_on_fiber n key f hx2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul]
  rw [e1, e2, avgOn]
  field_simp

/-- **Donsker–Varadhan against a marginal**: for a `key`-measurable `φ`,
`E_{μ_key} φ ≤ KL(μ_key‖π_key) + log E_π e^φ`. -/
theorem dv_marginal {κ : Type*} [DecidableEq κ] (n : ℕ) (key : DyckWordN n → κ)
    (f φ : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) (hnorm : avgOn n univ f = 1)
    (hφ : ∀ x y, key x = key y → φ x = φ y) :
    avgOn n univ (fun x => f x * φ x)
      ≤ ent n (condAvg n key f)
        + Real.log (avgOn n univ (fun x => Real.exp (φ x))) := by
  have havg : avgOn n univ (condAvg n key f) = 1 := by
    simp only [avgOn] at hnorm ⊢
    rw [sum_condAvg]
    exact hnorm
  have h1 : avgOn n univ (fun x => f x * φ x)
      = avgOn n univ (fun x => condAvg n key f x * φ x) := by
    simp only [avgOn]
    rw [sum_measurable_mul n key f φ hφ]
  rw [h1]
  exact donsker_varadhan_ent n (condAvg n key f) φ (condAvg_pos n key f hf) havg

/-- **Two-ended entropy bound, conditional on the correlation estimate**
(paper Lemma `lem:twoended`).  Given a pointwise bound `log R ≤ B + (φ+ψ)/3` with `φ`
`X`-measurable and `ψ` `Y`-measurable, and exponential-moment bounds `Bx`,
`By` for `φ`, `ψ` under `π`, the two ends satisfy
`H_X + H_Y ≤ (3/2) H(f) + (3/2) B + (Bx+By)/2`. -/
theorem twoEnded_entropy_bound_of {κ ρ : Type*} [DecidableEq κ] [DecidableEq ρ]
    (n : ℕ) (keyX : DyckWordN n → κ) (keyY : DyckWordN n → ρ)
    (f φ ψ : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) (hnorm : avgOn n univ f = 1)
    (hφ : ∀ x y, keyX x = keyX y → φ x = φ y)
    (hψ : ∀ x y, keyY x = keyY y → ψ x = ψ y)
    (B Bx By : ℝ)
    (hR : ∀ x, logCorr n keyX keyY x ≤ B + (φ x + ψ x) / 3)
    (hBx : Real.log (avgOn n univ (fun x => Real.exp (φ x))) ≤ Bx)
    (hBy : Real.log (avgOn n univ (fun x => Real.exp (ψ x))) ≤ By) :
    ent n (condAvg n keyX f) + ent n (condAvg n keyY f)
      ≤ 3 / 2 * ent n f + 3 / 2 * B + (Bx + By) / 2 := by
  classical
  have hMpos := univ_card_pos n
  have hMne : ((univ : Finset (DyckWordN n)).card : ℝ) ≠ 0 := hMpos.ne'
  have hfsum : ∑ x, f x = ((univ : Finset (DyckWordN n)).card : ℝ) := by
    simp only [avgOn] at hnorm
    rw [div_eq_one_iff_eq hMne] at hnorm
    exact hnorm
  have hRsum : ∑ x, f x * logCorr n keyX keyY x
      ≤ B * (∑ x, f x) + ((∑ x, f x * φ x) + (∑ x, f x * ψ x)) / 3 := by
    have hpt : ∀ x ∈ (univ : Finset (DyckWordN n)),
        f x * logCorr n keyX keyY x ≤ B * f x + (f x * φ x + f x * ψ x) / 3 := by
      intro x _
      have h := mul_le_mul_of_nonneg_left (hR x) (hf x).le
      have e2 : f x * (B + (φ x + ψ x) / 3)
          = B * f x + (f x * φ x + f x * ψ x) / 3 := by ring
      linarith [h, e2]
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_add_distrib]
  have hRavg : avgOn n univ (fun x => f x * logCorr n keyX keyY x)
      ≤ B + (avgOn n univ (fun x => f x * φ x)
        + avgOn n univ (fun x => f x * ψ x)) / 3 := by
    rw [hfsum] at hRsum
    simp only [avgOn]
    rw [div_le_iff₀ hMpos]
    refine hRsum.trans (le_of_eq ?_)
    field_simp
  have hDVx := dv_marginal n keyX f φ hf hnorm hφ
  have hDVy := dv_marginal n keyY f ψ hf hnorm hψ
  have hA := twoEnded_assembly n keyX keyY f hf hnorm
  have hDP := ent_condAvg_le n (fun y => (keyX y, keyY y)) f (fun x => (hf x).le)
  linarith [hA, hDP, hRavg, hDVx, hDVy, hBx, hBy]

/-- The exponential moment of Lemma `lem:height` is exactly the `avgOn` appearing in the
Donsker–Varadhan bound, so `log_bdyExpMoment_le` supplies `Bx = 8 log(en)`. -/
lemma avgOn_exp_bdyHeight (n s : ℕ) :
    avgOn n univ (fun x : DyckWordN n => Real.exp ((bdyHeight n s x.1 : ℝ) ^ 2 / n))
      = bdyExpMoment n s := by
  simp only [avgOn, bdyExpMoment, Finset.card_univ]

end TwoEnded
end DyckCert
