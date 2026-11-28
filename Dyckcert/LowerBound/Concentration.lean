/-
Concentration of the midpoint height (paper Lemma `lem:azuma`): a measure-free
Chernoff/Hoeffding argument carried out directly on the transition matrix.

Chain of helpers:
* `P_nonneg`, `sum_P_eq_one`, `dist_delta_nonneg` — the chain is stochastic;
* `abs_height_step_sub_le` — one proposed swap moves the midpoint height
  by at most 2;
* `avg_exp_le` — averaged chord (Hoeffding) bound, using mathlib's
  `Real.exp_mul_le_cosh_add_mul_sinh` and `Real.cosh_le_exp_half_sq`;
* `step_mgf_le` — one-step contraction of the exponential moment;
* `dist_mgf_le` — induction over time;
* `concentration_height` — Markov/Chernoff conclusion, constant 128.

These are stated via `height` because `midHeight` lives downstream in
`Setup/Toolkit.lean`; `drift_concentration` there is `concentration_height`
modulo unfolding `midHeight`.
-/
import Dyckcert.LowerBound.Drift
namespace DyckCert

open Finset

/-- Transition probabilities are nonnegative. -/
lemma P_nonneg (n : ℕ) (x y : DyckWordN n) : 0 ≤ P n x y := by
  unfold P
  positivity

/-- The transition matrix is row-stochastic. -/
lemma sum_P_eq_one (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    ∑ y, (P n x y : ℝ) = 1 := by
  have hNnat : 0 < numPairs n := Nat.mul_pos (by omega) (by omega)
  have hNpos : (0 : ℝ) < (numPairs n : ℝ) := by exact_mod_cast hNnat
  have h : ∑ y, (P n x y : ℝ) * (1 : ℝ)
      = (∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
          (1 : ℝ)) / (numPairs n : ℝ) :=
    sum_P_mul n x fun _ => (1 : ℝ)
  simp only [mul_one] at h
  rw [h, Finset.sum_const, nsmul_eq_mul, card_pairs, mul_one, div_self hNpos.ne']

/-- `stepDist` preserves nonnegativity. -/
lemma stepDist_nonneg (n : ℕ) (μ : DyckWordN n → ℚ) (hμ : ∀ x, 0 ≤ μ x)
    (y : DyckWordN n) : 0 ≤ stepDist n μ y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (P_nonneg n x y)

/-- The chain distribution started at a point mass stays nonnegative. -/
lemma dist_delta_nonneg (n : ℕ) (x₀ : DyckWordN n) (t : ℕ) (y : DyckWordN n) :
    0 ≤ dist n (delta n x₀) t y := by
  induction t generalizing y with
  | zero =>
    simp only [dist, Function.iterate_zero, id_eq, delta]
    split <;> norm_num
  | succ t ih =>
    simp only [dist, Function.iterate_succ_apply']
    exact stepDist_nonneg n _ (fun z => ih z) y

/-- Bounded increments: one proposed transposition changes the midpoint
height by at most `2`. -/
lemma abs_height_step_sub_le (n : ℕ) (x : DyckWordN n) (i j : Fin (2 * n))
    (hij : i < j) :
    |height n (step n x i j).1 n - height n x.1 n| ≤ 2 := by
  cases hi : x.1 i <;> cases hj : x.1 j
  · -- D-D: no-op
    rw [step_eq_self_of_eq x i j (by rw [hi, hj])]
    simp
  · -- D-U: raising move, always legal
    have hd := isDyck_swap_of_lt x.1 x.2 i j hij hi hj
    have hh : height n (step n x i j).1 n
        = height n x.1 n + 2 * ((if (i : ℕ) < n then (1 : ℤ) else 0)
            - (if (j : ℕ) < n then (1 : ℤ) else 0)) := by
      rw [step_eq_of_legal x i j hd]
      exact height_swapWord n x.1 i j (ne_of_lt hij) hi hj n
    rw [hh, add_sub_cancel_left]
    split_ifs <;> norm_num
  · -- U-D: possibly rejected
    by_cases hd : IsDyck n (swapWord n x.1 i j)
    · have hcomm : swapWord n x.1 i j = swapWord n x.1 j i := by
        simp only [swapWord]
        rw [Equiv.swap_comm]
      have hh : height n (step n x i j).1 n
          = height n x.1 n + 2 * ((if (j : ℕ) < n then (1 : ℤ) else 0)
              - (if (i : ℕ) < n then (1 : ℤ) else 0)) := by
        rw [step_eq_of_legal x i j hd]
        change height n (swapWord n x.1 i j) n = _
        rw [hcomm]
        exact height_swapWord n x.1 j i (Ne.symm (ne_of_lt hij)) hj hi n
      rw [hh, add_sub_cancel_left]
      split_ifs <;> norm_num
    · rw [step_eq_of_illegal x i j hd]
      simp
  · -- U-U: no-op
    rw [step_eq_self_of_eq x i j (by rw [hi, hj])]
    simp

/-- The expected midpoint height after one step deviates from the current
midpoint height by at most `2`. -/
lemma abs_expHeight_sub_le (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    |(∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)) - (height n x.1 n : ℝ)| ≤ 2 := by
  have hNnat : 0 < numPairs n := Nat.mul_pos (by omega) (by omega)
  have hNpos : (0 : ℝ) < (numPairs n : ℝ) := by exact_mod_cast hNnat
  have hpair : ∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)
      = (∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
          (height n (step n x p.1 p.2).1 n : ℝ)) / (numPairs n : ℝ) :=
    sum_P_mul n x fun y => (height n y.1 n : ℝ)
  have hsub : ∑ p ∈ univ.filter (fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2),
        ((height n (step n x p.1 p.2).1 n : ℝ) - (height n x.1 n : ℝ))
      = (∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
          (height n (step n x p.1 p.2).1 n : ℝ))
        - (numPairs n : ℝ) * (height n x.1 n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_pairs]
  have heq : (∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)) - (height n x.1 n : ℝ)
      = (∑ p ∈ univ.filter (fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2),
          ((height n (step n x p.1 p.2).1 n : ℝ) - (height n x.1 n : ℝ)))
        / (numPairs n : ℝ) := by
    rw [hpair, hsub, sub_div]
    congr 1
    rw [mul_comm (numPairs n : ℝ) (height n x.1 n : ℝ), mul_div_assoc,
      div_self hNpos.ne', mul_one]
  rw [heq, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |∑ p ∈ univ.filter (fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2),
        ((height n (step n x p.1 p.2).1 n : ℝ) - (height n x.1 n : ℝ))|
      ≤ ∑ p ∈ univ.filter (fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2),
          |(height n (step n x p.1 p.2).1 n : ℝ) - (height n x.1 n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ univ.filter (fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2), (2 : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact_mod_cast abs_height_step_sub_le n x p.1 p.2 (Finset.mem_filter.mp hp).2
    _ = 2 * (numPairs n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_pairs, mul_comm]

/-- Averaged Hoeffding chord bound: if every value `w p` lies within `4` of
`c` and the deviations from `c` sum to zero over `A`, then the sum of
`exp (-(s * w p))` is at most `card A * exp (-(s * c) + 8 * s ^ 2)`.
The linear term of the chord bound cancels exactly by the centering
hypothesis; the constant term is handled by `Real.cosh_le_exp_half_sq`. -/
lemma avg_exp_le {ι : Type*} (A : Finset ι) (w : ι → ℝ) (c s : ℝ)
    (hdev : ∀ p ∈ A, |w p - c| ≤ 4)
    (hsum : ∑ p ∈ A, (w p - c) = 0) :
    ∑ p ∈ A, Real.exp (-(s * w p)) ≤ (A.card : ℝ) * Real.exp (-(s * c) + 8 * s ^ 2) := by
  have hterm : ∀ p ∈ A, Real.exp (-(s * w p))
      ≤ Real.exp (-(s * c)) *
        (Real.cosh (4 * s) - (w p - c) / 4 * Real.sinh (4 * s)) := by
    intro p hp
    have hu : |(-((w p - c) / 4))| ≤ 1 := by
      rw [abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have h := hdev p hp
      linarith
    have h := Real.exp_mul_le_cosh_add_mul_sinh hu (4 * s)
    have harg : -((w p - c) / 4) * (4 * s) = -(s * w p) + s * c := by ring
    rw [harg] at h
    have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(s * c))).le
    calc Real.exp (-(s * w p))
        = Real.exp (-(s * c)) * Real.exp (-(s * w p) + s * c) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(s * c)) *
            (Real.cosh (4 * s) + -((w p - c) / 4) * Real.sinh (4 * s)) := h2
      _ = Real.exp (-(s * c)) *
            (Real.cosh (4 * s) - (w p - c) / 4 * Real.sinh (4 * s)) := by ring
  have hcosh : Real.cosh (4 * s) ≤ Real.exp (8 * s ^ 2) := by
    have h := Real.cosh_le_exp_half_sq (4 * s)
    have h2 : (4 * s) ^ 2 / 2 = 8 * s ^ 2 := by ring
    rwa [h2] at h
  calc ∑ p ∈ A, Real.exp (-(s * w p))
      ≤ ∑ p ∈ A, Real.exp (-(s * c)) *
          (Real.cosh (4 * s) - (w p - c) / 4 * Real.sinh (4 * s)) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-(s * c)) * ((A.card : ℝ) * Real.cosh (4 * s)
          - Real.sinh (4 * s) / 4 * ∑ p ∈ A, (w p - c)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun p _ => by ring
    _ = (A.card : ℝ) * (Real.exp (-(s * c)) * Real.cosh (4 * s)) := by
        rw [hsum, mul_zero, sub_zero]; ring
    _ ≤ (A.card : ℝ) * (Real.exp (-(s * c)) * Real.exp (8 * s ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
    _ = (A.card : ℝ) * Real.exp (-(s * c) + 8 * s ^ 2) := by
        rw [Real.exp_add]

/-- Conditional Hoeffding step: one application of the transition matrix
contracts the exponential moment of the midpoint height (via the certified
drift inequality `drift_height`). -/
lemma step_mgf_le (n : ℕ) (hn : 2 ≤ n) (x : DyckWordN n) (s : ℝ) (hs : 0 ≤ s) :
    ∑ y, (P n x y : ℝ) * Real.exp (-(s * (height n y.1 n : ℝ))) ≤
      Real.exp (-(s * ((1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ)))
        + 8 * s ^ 2) := by
  have hNnat : 0 < numPairs n := Nat.mul_pos (by omega) (by omega)
  have hNpos : (0 : ℝ) < (numPairs n : ℝ) := by exact_mod_cast hNnat
  have hEWpair : ∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)
      = (∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
          (height n (step n x p.1 p.2).1 n : ℝ)) / (numPairs n : ℝ) :=
    sum_P_mul n x fun y => (height n y.1 n : ℝ)
  have hLHS : ∑ y, (P n x y : ℝ) * Real.exp (-(s * (height n y.1 n : ℝ)))
      = (∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
          Real.exp (-(s * (height n (step n x p.1 p.2).1 n : ℝ)))) / (numPairs n : ℝ) :=
    sum_P_mul n x fun y => Real.exp (-(s * (height n y.1 n : ℝ)))
  have hzero : ∑ p ∈ univ.filter (fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2),
      ((height n (step n x p.1 p.2).1 n : ℝ)
        - ∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_pairs, hEWpair,
      mul_div_assoc', mul_div_cancel_left₀ _ hNpos.ne', sub_self]
  have hdev : ∀ p ∈ univ.filter (fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2),
      |(height n (step n x p.1 p.2).1 n : ℝ)
        - ∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)| ≤ 4 := by
    intro p hp
    have h1 : |(height n (step n x p.1 p.2).1 n : ℝ) - (height n x.1 n : ℝ)| ≤ 2 := by
      exact_mod_cast abs_height_step_sub_le n x p.1 p.2 (Finset.mem_filter.mp hp).2
    have h2 := abs_expHeight_sub_le n (by omega : 1 ≤ n) x
    have h3 : (height n (step n x p.1 p.2).1 n : ℝ)
          - ∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)
        = ((height n (step n x p.1 p.2).1 n : ℝ) - (height n x.1 n : ℝ))
          - ((∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)) - (height n x.1 n : ℝ)) := by
      ring
    rw [h3]
    have h4 := abs_sub ((height n (step n x p.1 p.2).1 n : ℝ) - (height n x.1 n : ℝ))
      ((∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)) - (height n x.1 n : ℝ))
    linarith
  have hmain := avg_exp_le (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2)
      (fun p => (height n (step n x p.1 p.2).1 n : ℝ))
      (∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ)) s hdev hzero
  rw [card_pairs] at hmain
  rw [hLHS, div_le_iff₀ hNpos]
  have hdrift := drift_height n hn x
  have hexp : Real.exp (-(s * (∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ))) + 8 * s ^ 2)
      ≤ Real.exp (-(s * ((1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ)))
          + 8 * s ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h5 := mul_le_mul_of_nonneg_left hdrift hs
    linarith
  calc ∑ p ∈ univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2,
        Real.exp (-(s * (height n (step n x p.1 p.2).1 n : ℝ)))
      ≤ (numPairs n : ℝ) *
          Real.exp (-(s * (∑ y, (P n x y : ℝ) * (height n y.1 n : ℝ))) + 8 * s ^ 2) := hmain
    _ ≤ (numPairs n : ℝ) *
          Real.exp (-(s * ((1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ)))
            + 8 * s ^ 2) := mul_le_mul_of_nonneg_left hexp hNpos.le
    _ = Real.exp (-(s * ((1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ)))
          + 8 * s ^ 2) * (numPairs n : ℝ) := mul_comm _ _

/-- Exponential-moment induction over time: after `t` steps from the
mountain, `E[exp (-c·H_t)] ≤ exp (-c·ρ^t·n + 8c²·Σ_{k<t} ρ^{2k})`. -/
lemma dist_mgf_le (n : ℕ) (hn : 2 ≤ n) (x₀ : DyckWordN n)
    (hx₀ : height n x₀.1 n = n) (t : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ y, (dist n (delta n x₀) t y : ℝ) * Real.exp (-(c * (height n y.1 n : ℝ))) ≤
      Real.exp (-(c * (1 - 2 / (2 * (n : ℝ) - 1)) ^ t * n)
        + 8 * c ^ 2 * ∑ k ∈ Finset.range t, ((1 - 2 / (2 * (n : ℝ) - 1)) ^ 2) ^ k) := by
  induction t generalizing c hc with
  | zero =>
    have hLHS : ∑ y, (dist n (delta n x₀) 0 y : ℝ)
          * Real.exp (-(c * (height n y.1 n : ℝ)))
        = Real.exp (-(c * (n : ℝ))) := by
      rw [Finset.sum_eq_single x₀]
      · simp only [dist, Function.iterate_zero, id_eq, delta]
        rw [if_pos trivial, hx₀]
        push_cast
        rw [one_mul]
      · intro b _ hb
        simp only [dist, Function.iterate_zero, id_eq, delta, if_neg hb, Rat.cast_zero,
          zero_mul]
      · intro h
        exact absurd (Finset.mem_univ x₀) h
    rw [hLHS]
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty,
      mul_zero, add_zero]
    exact le_rfl
  | succ t ih =>
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have hρ0 : (0 : ℝ) ≤ 1 - 2 / (2 * (n : ℝ) - 1) := by
      rw [sub_nonneg, div_le_one hden]
      linarith
    have hswap : ∑ y, (dist n (delta n x₀) (t + 1) y : ℝ)
          * Real.exp (-(c * (height n y.1 n : ℝ)))
        = ∑ x, (dist n (delta n x₀) t x : ℝ) *
            ∑ y, (P n x y : ℝ) * Real.exp (-(c * (height n y.1 n : ℝ))) := by
      have hstep : ∀ y, (dist n (delta n x₀) (t + 1) y : ℝ)
          = ∑ x, (dist n (delta n x₀) t x : ℝ) * (P n x y : ℝ) := by
        intro y
        have h6 : dist n (delta n x₀) (t + 1) y
            = ∑ x, dist n (delta n x₀) t x * P n x y := by
          simp only [dist, Function.iterate_succ_apply']
          rfl
        rw [h6]
        push_cast
        rfl
      calc ∑ y, (dist n (delta n x₀) (t + 1) y : ℝ)
            * Real.exp (-(c * (height n y.1 n : ℝ)))
          = ∑ y, ∑ x, (dist n (delta n x₀) t x : ℝ) * (P n x y : ℝ)
              * Real.exp (-(c * (height n y.1 n : ℝ))) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hstep y, Finset.sum_mul]
        _ = ∑ x, ∑ y, (dist n (delta n x₀) t x : ℝ) * (P n x y : ℝ)
              * Real.exp (-(c * (height n y.1 n : ℝ))) := Finset.sum_comm
        _ = ∑ x, (dist n (delta n x₀) t x : ℝ) *
              ∑ y, (P n x y : ℝ) * Real.exp (-(c * (height n y.1 n : ℝ))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
    rw [hswap]
    have hstepbd : ∀ x : DyckWordN n,
        (dist n (delta n x₀) t x : ℝ) *
            ∑ y, (P n x y : ℝ) * Real.exp (-(c * (height n y.1 n : ℝ)))
          ≤ (dist n (delta n x₀) t x : ℝ) *
            (Real.exp (8 * c ^ 2) *
              Real.exp (-(c * (1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ)))) := by
      intro x
      have hμ : (0 : ℝ) ≤ (dist n (delta n x₀) t x : ℝ) := by
        exact_mod_cast dist_delta_nonneg n x₀ t x
      refine mul_le_mul_of_nonneg_left ?_ hμ
      calc ∑ y, (P n x y : ℝ) * Real.exp (-(c * (height n y.1 n : ℝ)))
          ≤ Real.exp (-(c * ((1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ)))
              + 8 * c ^ 2) := step_mgf_le n hn x c hc
        _ = Real.exp (8 * c ^ 2) *
              Real.exp (-(c * (1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ))) := by
            rw [← Real.exp_add]
            congr 1
            ring
    calc ∑ x, (dist n (delta n x₀) t x : ℝ) *
          ∑ y, (P n x y : ℝ) * Real.exp (-(c * (height n y.1 n : ℝ)))
        ≤ ∑ x, (dist n (delta n x₀) t x : ℝ) *
            (Real.exp (8 * c ^ 2) *
              Real.exp (-(c * (1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ)))) :=
          Finset.sum_le_sum fun x _ => hstepbd x
      _ = Real.exp (8 * c ^ 2) * ∑ x, (dist n (delta n x₀) t x : ℝ) *
            Real.exp (-(c * (1 - 2 / (2 * (n : ℝ) - 1)) * (height n x.1 n : ℝ))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ Real.exp (8 * c ^ 2) *
            Real.exp (-(c * (1 - 2 / (2 * (n : ℝ) - 1))
                * (1 - 2 / (2 * (n : ℝ) - 1)) ^ t * n)
              + 8 * (c * (1 - 2 / (2 * (n : ℝ) - 1))) ^ 2
                * ∑ k ∈ Finset.range t, ((1 - 2 / (2 * (n : ℝ) - 1)) ^ 2) ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact ih (c * (1 - 2 / (2 * (n : ℝ) - 1))) (mul_nonneg hc hρ0)
      _ = Real.exp (-(c * (1 - 2 / (2 * (n : ℝ) - 1)) ^ (t + 1) * n)
            + 8 * c ^ 2 * ∑ k ∈ Finset.range (t + 1),
              ((1 - 2 / (2 * (n : ℝ) - 1)) ^ 2) ^ k) := by
          rw [← Real.exp_add]
          congr 1
          rw [geom_sum_succ, pow_succ]
          ring

/-- Geometric-sum bound: `Σ_{k<t} ρ^{2k} ≤ n` for `ρ = 1 - 2/(2n-1)`,
since `1 - ρ² ≥ 1 - ρ = 2/(2n-1) ≥ 1/n`. -/
lemma geom_sum_sq_le (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    ∑ k ∈ Finset.range t, ((1 - 2 / (2 * (n : ℝ) - 1)) ^ 2) ^ k ≤ (n : ℝ) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hρ0 : (0 : ℝ) ≤ 1 - 2 / (2 * (n : ℝ) - 1) := by
    rw [sub_nonneg, div_le_one hden]
    linarith
  have hρ1 : 1 - 2 / (2 * (n : ℝ) - 1) < 1 := by
    have hpos : (0 : ℝ) < 2 / (2 * (n : ℝ) - 1) := by positivity
    linarith
  set ρ : ℝ := 1 - 2 / (2 * (n : ℝ) - 1) with hρdef
  have hsq1 : ρ ^ 2 < 1 := by nlinarith
  have hpos : (0 : ℝ) < 1 - ρ ^ 2 := by linarith
  refine le_of_mul_le_mul_right ?_ hpos
  have hgs : (∑ k ∈ Finset.range t, (ρ ^ 2) ^ k) * (1 - ρ ^ 2)
      = 1 - (ρ ^ 2) ^ t := by
    have h := geom_sum_mul (ρ ^ 2) t
    linear_combination -h
  rw [hgs]
  have hrt : (0 : ℝ) ≤ (ρ ^ 2) ^ t := by positivity
  have e2 : (1 : ℝ) ≤ (n : ℝ) * (1 - ρ) := by
    have e1 : 1 - ρ = 2 / (2 * (n : ℝ) - 1) := by rw [hρdef]; ring
    rw [e1, mul_div_assoc', le_div_iff₀ hden]
    linarith
  have hn1 : 1 ≤ (n : ℝ) * (1 - ρ ^ 2) := by
    have e3 : (n : ℝ) * (1 - ρ ^ 2) = ((n : ℝ) * (1 - ρ)) * (1 + ρ) := by ring
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ ((n : ℝ) * (1 - ρ)) * (1 + ρ) := by
          apply mul_le_mul e2 (by linarith) (by norm_num) (by linarith)
      _ = (n : ℝ) * (1 - ρ ^ 2) := e3.symm
  linarith

/-- **Concentration of the midpoint height** (paper Lemma `lem:azuma`): started from the
mountain, after `t` steps the mass at or below `(n/2)·ρ^t` is at most
`exp (-n·ρ^{2t}/128)`.  Chernoff with `λ = ρ^t/32`.  Stated via `height`;
`drift_concentration` in `Setup/Toolkit.lean` is this statement through
`midHeight`. -/
theorem concentration_height (n : ℕ) (hn : 2 ≤ n) (x₀ : DyckWordN n)
    (hx₀ : height n x₀.1 n = n) (t : ℕ) :
    (∑ y ∈ univ.filter
        (fun y => (height n y.1 n : ℝ) ≤ (n : ℝ) / 2 * (1 - 2 / (2 * (n : ℝ) - 1)) ^ t),
        (dist n (delta n x₀) t y : ℝ)) ≤
      Real.exp (-((n : ℝ) * (1 - 2 / (2 * (n : ℝ) - 1)) ^ (2 * t)) / 128) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hρ0 : (0 : ℝ) ≤ 1 - 2 / (2 * (n : ℝ) - 1) := by
    rw [sub_nonneg, div_le_one hden]
    linarith
  set ρ : ℝ := 1 - 2 / (2 * (n : ℝ) - 1) with hρdef
  have hc : (0 : ℝ) ≤ ρ ^ t / 32 := by positivity
  have hmgf := dist_mgf_le n hn x₀ hx₀ t (ρ ^ t / 32) hc
  rw [← hρdef] at hmgf
  have hgeom := geom_sum_sq_le n hn t
  rw [← hρdef] at hgeom
  have hmono : Real.exp (-(ρ ^ t / 32 * ρ ^ t * (n : ℝ))
        + 8 * (ρ ^ t / 32) ^ 2 * ∑ k ∈ Finset.range t, (ρ ^ 2) ^ k)
      ≤ Real.exp (-(ρ ^ t / 32 * ρ ^ t * (n : ℝ))
        + 8 * (ρ ^ t / 32) ^ 2 * (n : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h8 : (0 : ℝ) ≤ 8 * (ρ ^ t / 32) ^ 2 := by positivity
    have h9 := mul_le_mul_of_nonneg_left hgeom h8
    linarith
  have hnn : ∀ y : DyckWordN n, (0 : ℝ) ≤ (dist n (delta n x₀) t y : ℝ) := fun y => by
    exact_mod_cast dist_delta_nonneg n x₀ t y
  have hdrop : ∑ y ∈ univ.filter
        (fun y => (height n y.1 n : ℝ) ≤ (n : ℝ) / 2 * ρ ^ t),
        (dist n (delta n x₀) t y : ℝ) * Real.exp (-(ρ ^ t / 32 * (height n y.1 n : ℝ)))
      ≤ ∑ y, (dist n (delta n x₀) t y : ℝ)
          * Real.exp (-(ρ ^ t / 32 * (height n y.1 n : ℝ))) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro y _ _
    exact mul_nonneg (hnn y) (Real.exp_pos _).le
  have hev : Real.exp (-(ρ ^ t / 32 * ((n : ℝ) / 2 * ρ ^ t))) *
        ∑ y ∈ univ.filter
          (fun y => (height n y.1 n : ℝ) ≤ (n : ℝ) / 2 * ρ ^ t),
          (dist n (delta n x₀) t y : ℝ)
      ≤ ∑ y ∈ univ.filter
          (fun y => (height n y.1 n : ℝ) ≤ (n : ℝ) / 2 * ρ ^ t),
          (dist n (delta n x₀) t y : ℝ)
            * Real.exp (-(ρ ^ t / 32 * (height n y.1 n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hy' := (Finset.mem_filter.mp hy).2
    rw [mul_comm (Real.exp (-(ρ ^ t / 32 * ((n : ℝ) / 2 * ρ ^ t))))
      ((dist n (delta n x₀) t y : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (hnn y)
    apply Real.exp_le_exp.mpr
    have h10 := mul_le_mul_of_nonneg_left hy' hc
    linarith
  have hchain := le_trans hev (le_trans hdrop (le_trans hmgf hmono))
  have hmul := mul_le_mul_of_nonneg_left hchain
    (Real.exp_pos (ρ ^ t / 32 * ((n : ℝ) / 2 * ρ ^ t))).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    ← Real.exp_add] at hmul
  have hexp_eq : ρ ^ t / 32 * ((n : ℝ) / 2 * ρ ^ t)
      + (-(ρ ^ t / 32 * ρ ^ t * (n : ℝ)) + 8 * (ρ ^ t / 32) ^ 2 * (n : ℝ))
      = -((n : ℝ) * ρ ^ (2 * t)) / 128 := by
    rw [pow_mul']
    ring
  rw [hexp_eq] at hmul
  exact hmul

end DyckCert
