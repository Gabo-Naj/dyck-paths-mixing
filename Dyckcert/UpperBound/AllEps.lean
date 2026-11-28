/-
# Theorem `thm:main` for every fixed error threshold

The paper (§`sec:disc`): "For a general fixed ε' the upper bound follows by the standard inequality
`d(t+s) ≤ 2 d(t) d(s)`, where `d(t) := max_x ‖P_n^t(x,·) − π‖_TV`."

* `dmax n t`                 : `d(t) = max_x ‖P_n^t(x,·) − π‖_TV`.
* `tvDist_dist_add_le`       : `‖P_n^{t+s}(x₀,·) − π‖_TV ≤ 2 d(t) d(s)` (submultiplicativity).
* `mixing_upper_all_eps`     : `t_mix(ε') = O_{ε'}(n log n)`, from `mixing_upper_main`.

Proof of the submultiplicativity: with `a_z := P^t(x₀,z) − π(z)` (so `∑ a_z = 0`),
`P^{t+s}(x₀,y) − π(y) = ∑_z a_z (P^s(z,y) − π(y))`, hence
`∑_y |P^{t+s}(x₀,y) − π(y)| ≤ ∑_z |a_z| · 2‖P^s(z,·) − π‖_TV ≤ 2‖P^t(x₀,·) − π‖_TV · 2 d(s)`.
-/
import Dyckcert.Core

namespace DyckCert

open Finset

/-- The state space is nonempty (it contains the mountain `UⁿDⁿ`). -/
instance instNonemptyDyckWordN (n : ℕ) : Nonempty (DyckWordN n) :=
  ⟨⟨fun i : Fin (2 * n) => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩

/-- `d(t) := max_x ‖P_n^t(x,·) − π‖_TV`, the worst-case distance to stationarity. -/
def dmax (n t : ℕ) : ℚ :=
  (univ : Finset (DyckWordN n)).sup' univ_nonempty
    (fun x => tvDist n (dist n (delta n x) t) (pi' n))

namespace AllEps

lemma le_dmax (n t : ℕ) (x : DyckWordN n) :
    tvDist n (dist n (delta n x) t) (pi' n) ≤ dmax n t :=
  Finset.le_sup' (fun x => tvDist n (dist n (delta n x) t) (pi' n)) (mem_univ x)

lemma tvDist_nonneg (n : ℕ) (μ ν : DyckWordN n → ℚ) : 0 ≤ tvDist n μ ν := by
  unfold tvDist
  have : 0 ≤ ∑ x, |μ x - ν x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  linarith

lemma dmax_nonneg (n t : ℕ) : 0 ≤ dmax n t := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (DyckWordN n))
  exact le_trans (tvDist_nonneg n _ _) (le_dmax n t x)

lemma dist_succ (n : ℕ) (μ : DyckWordN n → ℚ) (t : ℕ) :
    dist n μ (t + 1) = stepDist n (dist n μ t) := by
  unfold dist
  rw [Function.iterate_succ_apply']

lemma dist_add (n : ℕ) (μ : DyckWordN n → ℚ) (t s : ℕ) :
    dist n μ (t + s) = dist n (dist n μ t) s := by
  unfold dist
  rw [show t + s = s + t from Nat.add_comm t s, Function.iterate_add_apply]

/-- Linearity of the chain: `μ P^t = ∑_z μ(z) P^t(z,·)`. -/
lemma dist_eq_sum (n : ℕ) (μ : DyckWordN n → ℚ) (t : ℕ) (y : DyckWordN n) :
    dist n μ t y = ∑ z, μ z * dist n (delta n z) t y := by
  induction t generalizing y with
  | zero =>
    simp [dist, delta]
  | succ t ih =>
    rw [dist_succ]
    simp only [stepDist, ih, dist_succ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring

/-- The chain preserves total mass. -/
lemma sum_dist (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℚ) (t : ℕ) :
    ∑ y, dist n μ t y = ∑ y, μ y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [dist_succ, ← ih]
    simp only [stepDist]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by
      rw [← Finset.mul_sum, sum_P_eq_one_rat n hn x, mul_one]

lemma sum_delta (n : ℕ) (x₀ : DyckWordN n) : ∑ y, delta n x₀ y = 1 := by
  simp [delta]

lemma sum_pi' (n : ℕ) : ∑ y, pi' n y = 1 := by
  have hc : (Fintype.card (DyckWordN n) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := DyckWordN n)).ne'
  simp only [pi', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Key estimate: for `μ, ν` of equal mass, `‖μP^s − νP^s‖_TV ≤ 2‖μ − ν‖_TV · d(s)`. -/
lemma tvDist_dist_le_dmax (n : ℕ) (μ ν : DyckWordN n → ℚ)
    (hmass : ∑ z, μ z = ∑ z, ν z) (s : ℕ) :
    tvDist n (dist n μ s) (dist n ν s) ≤ 2 * tvDist n μ ν * dmax n s := by
  set Q : DyckWordN n → DyckWordN n → ℚ := fun z y => dist n (delta n z) s y with hQ
  have hpt : ∀ y, dist n μ s y - dist n ν s y
      = ∑ z, (μ z - ν z) * (Q z y - pi' n y) := by
    intro y
    have h0 : ∑ z, (μ z - ν z) * pi' n y = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hmass, sub_self, zero_mul]
    rw [dist_eq_sum n μ s y, dist_eq_sum n ν s y, ← Finset.sum_sub_distrib]
    have : ∑ z, (μ z - ν z) * (Q z y - pi' n y)
        = ∑ z, (μ z * Q z y - ν z * Q z y) - ∑ z, (μ z - ν z) * pi' n y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [this, h0, sub_zero]
  have hrow : ∀ z, ∑ y, |Q z y - pi' n y| ≤ 2 * dmax n s := by
    intro z
    have := le_dmax n s z
    unfold tvDist at this
    simp only [hQ]
    linarith
  have key : ∑ y, |dist n μ s y - dist n ν s y|
      ≤ (∑ z, |μ z - ν z|) * (2 * dmax n s) := by
    calc ∑ y, |dist n μ s y - dist n ν s y|
        ≤ ∑ y, ∑ z, |μ z - ν z| * |Q z y - pi' n y| := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [hpt y]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          exact Finset.sum_congr rfl fun z _ => abs_mul _ _
      _ = ∑ z, |μ z - ν z| * ∑ y, |Q z y - pi' n y| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
      _ ≤ ∑ z, |μ z - ν z| * (2 * dmax n s) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hrow z) (abs_nonneg _)
      _ = (∑ z, |μ z - ν z|) * (2 * dmax n s) := by rw [Finset.sum_mul]
  unfold tvDist
  have : 2 * ((∑ z, |μ z - ν z|) / 2) * dmax n s
      = (∑ z, |μ z - ν z|) * (2 * dmax n s) / 2 := by ring
  rw [this]
  linarith

end AllEps

/-- **Submultiplicativity** `d(t+s) ≤ 2 d(t) d(s)`, pointwise in the starting state:
`‖P_n^{t+s}(x₀,·) − π‖_TV ≤ 2 d(t) d(s)`. -/
theorem tvDist_dist_add_le (n : ℕ) (hn : 1 ≤ n) (x₀ : DyckWordN n) (t s : ℕ) :
    tvDist n (dist n (delta n x₀) (t + s)) (pi' n) ≤ 2 * dmax n t * dmax n s := by
  have h := AllEps.tvDist_dist_le_dmax n (dist n (delta n x₀) t) (pi' n)
    (by rw [AllEps.sum_dist n hn, AllEps.sum_delta, AllEps.sum_pi']) s
  rw [dist_pi n hn s, ← AllEps.dist_add] at h
  refine le_trans h (mul_le_mul_of_nonneg_right ?_ (AllEps.dmax_nonneg n s))
  linarith [AllEps.le_dmax n t x₀]

/-- `d(t+s) ≤ 2 d(t) d(s)`. -/
theorem dmax_add_le (n : ℕ) (hn : 1 ≤ n) (t s : ℕ) :
    dmax n (t + s) ≤ 2 * dmax n t * dmax n s :=
  Finset.sup'_le _ _ fun x _ => tvDist_dist_add_le n hn x t s

namespace AllEps

/-- Iterating submultiplicativity: `2 d((k+1)T) ≤ (2 d(T))^(k+1)`. -/
lemma two_dmax_mul_le (n : ℕ) (hn : 1 ≤ n) (T : ℕ) :
    ∀ k : ℕ, 2 * dmax n ((k + 1) * T) ≤ (2 * dmax n T) ^ (k + 1)
  | 0 => by rw [zero_add, one_mul, pow_one]
  | k + 1 => by
    have ih := two_dmax_mul_le n hn T k
    have h := dmax_add_le n hn ((k + 1) * T) T
    have hT := dmax_nonneg n T
    rw [show (k + 1 + 1) * T = (k + 1) * T + T by ring, pow_succ]
    calc 2 * dmax n ((k + 1) * T + T)
        ≤ 2 * (2 * dmax n ((k + 1) * T) * dmax n T) := by linarith
      _ = (2 * dmax n ((k + 1) * T)) * (2 * dmax n T) := by ring
      _ ≤ (2 * dmax n T) ^ (k + 1) * (2 * dmax n T) :=
          mul_le_mul_of_nonneg_right ih (by linarith)

/-- For `n ≥ 2`, `n·log(en) ≥ 1`. -/
lemma one_le_nlog (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) :=
      le_mul_of_one_le_right (Real.exp_pos 1).le (by linarith)
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  nlinarith

end AllEps

/-- **Theorem `thm:main`, upper bound, for every fixed error threshold** `ε' > 0`:
`t_mix(ε') ≤ C_{ε'}·n·log(en)`, assuming only the Cryan–Guo–Mousa entropy contraction.
From `mixing_upper_main` (the case `ε' = 1/4`) and `d(t+s) ≤ 2 d(t) d(s)`. -/
theorem mixing_upper_all_eps (hCGM : OneSided.CGMContraction) (ε' : ℝ) (hε : 0 < ε') :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ,
      C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ (t : ℝ) →
      ∀ x₀ : DyckWordN n, (tvDist n (dist n (delta n x₀) t) (pi' n) : ℝ) ≤ ε' := by
  obtain ⟨C, hC, hmain⟩ := mixing_upper_main hCGM
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨((k : ℝ) + 1) * (C + 1), by positivity, ?_⟩
  intro n hn t ht x₀
  have hn1 : 1 ≤ n := by omega
  have hL1 := AllEps.one_le_nlog n hn
  set L : ℝ := (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) with hL
  set T : ℕ := ⌈C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ))⌉₊ with hT
  -- `d(T) ≤ 1/4` by the main theorem.
  have hdT : dmax n T ≤ 1 / 4 := Finset.sup'_le _ _ fun x _ => by
    have h := hmain n hn T (Nat.le_ceil _) x
    have h' : ((tvDist n (dist n (delta n x) T) (pi' n) : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      exact h
    exact (Rat.cast_le (K := ℝ)).mp h'
  -- `d((k+1)T) ≤ (1/2)^(k+1)`.
  have hdK : dmax n ((k + 1) * T) ≤ (1 / 2 : ℚ) ^ (k + 1) := by
    have h1 := AllEps.two_dmax_mul_le n hn1 T k
    have h2 : (2 * dmax n T) ^ (k + 1) ≤ (1 / 2 : ℚ) ^ (k + 1) :=
      pow_le_pow_left₀ (by linarith [AllEps.dmax_nonneg n T]) (by linarith) (k + 1)
    have h3 := AllEps.dmax_nonneg n ((k + 1) * T)
    have h4 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (k + 1) := by positivity
    linarith
  -- `(k+1)T ≤ t`.
  have hKT : (k + 1) * T ≤ t := by
    have hCL : C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) = C * L := by
      rw [hL]; ring
    have hceil : (T : ℝ) < C * L + 1 := by
      rw [hT, hCL]
      exact Nat.ceil_lt_add_one (by positivity)
    have hreal : (((k + 1) * T : ℕ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hstep : ((k : ℝ) + 1) * (T : ℝ) ≤ ((k : ℝ) + 1) * (C * L + L) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0
      have hEq : ((k : ℝ) + 1) * (C + 1) * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
          = ((k : ℝ) + 1) * (C * L + L) := by rw [hL]; ring
      linarith
    exact_mod_cast hreal
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hKT
  have hq : tvDist n (dist n (delta n x₀) ((k + 1) * T + s)) (pi' n) ≤ (1 / 2 : ℚ) ^ (k + 1) :=
    le_trans (SectionTwelveAssembly.tvDist_dist_pi_le n hn1 (delta n x₀) _ s)
      (le_trans (AllEps.le_dmax n _ x₀) hdK)
  have hr : (tvDist n (dist n (delta n x₀) ((k + 1) * T + s)) (pi' n) : ℝ)
      ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hq
    rw [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    exact h
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith
  linarith

end DyckCert
