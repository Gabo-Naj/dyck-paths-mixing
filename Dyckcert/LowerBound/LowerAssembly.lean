/-
Assembly of the mixing-time lower bound (first headline theorem).

It combines the inputs of `Dyckcert/Setup/Toolkit.lean` (`mountain_exists`,
`drift_concentration`, `stationary_midHeight_tail`) and proves `mixing_lower` below.
-/
import Dyckcert.Setup.Toolkit
namespace DyckCert

open Finset Filter

/-- Total mass of the chain distribution started from a point mass. -/
lemma sum_dist_delta_one (n : ℕ) (hn : 1 ≤ n) (x₀ : DyckWordN n) (t : ℕ) :
    ∑ y, (dist n (delta n x₀) t y : ℝ) = 1 := by
  induction t with
  | zero =>
    simp only [dist, Function.iterate_zero, id_eq, delta]
    rw [Finset.sum_congr rfl fun y _ => by
      rw [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]]
    rw [Finset.sum_ite_eq' univ x₀ fun _ => (1 : ℝ)]
    simp
  | succ t ih =>
    have hstep : ∀ y, dist n (delta n x₀) (t + 1) y
        = stepDist n (dist n (delta n x₀) t) y := fun y => by
      simp only [dist, Function.iterate_succ_apply']
    calc ∑ y, (dist n (delta n x₀) (t + 1) y : ℝ)
        = ∑ y, ∑ x, (dist n (delta n x₀) t x : ℝ) * (P n x y : ℝ) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hstep y]
          simp only [stepDist]
          push_cast
          rfl
      _ = ∑ x, (dist n (delta n x₀) t x : ℝ) * ∑ y, (P n x y : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by
          rw [Finset.sum_congr rfl fun x _ => by rw [sum_P_eq_one n hn x, mul_one]]
          exact ih

/-- Total mass of the uniform distribution. -/
lemma sum_pi'_eq_one (n : ℕ) (h : Nonempty (DyckWordN n)) :
    ∑ x, (pi' n x : ℝ) = 1 := by
  have hc : 0 < Fintype.card (DyckWordN n) := Fintype.card_pos_iff.mpr h
  have hc' : ((Fintype.card (DyckWordN n) : ℝ)) ≠ 0 := by positivity
  simp only [pi']
  push_cast
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Mass that `pi'` gives to a subset, as a counting ratio. -/
lemma sum_pi'_filter (n : ℕ) (S : Finset (DyckWordN n)) :
    ∑ x ∈ S, (pi' n x : ℝ) = (S.card : ℝ) / Fintype.card (DyckWordN n) := by
  simp only [pi']
  push_cast
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **TV lower bound via a distinguishing event**: for probability vectors,
the difference of the masses of any event bounds total variation below. -/
lemma event_le_tvDist (n : ℕ) (μ ν : DyckWordN n → ℚ)
    (hμ : ∑ x, (μ x : ℝ) = 1) (hν : ∑ x, (ν x : ℝ) = 1)
    (S : Finset (DyckWordN n)) :
    (∑ x ∈ S, (μ x : ℝ)) - (∑ x ∈ S, (ν x : ℝ)) ≤ (tvDist n μ ν : ℝ) := by
  have htv : (tvDist n μ ν : ℝ) = (∑ x, |(μ x : ℝ) - (ν x : ℝ)|) / 2 := by
    simp only [tvDist]
    push_cast
    rfl
  have htotal : (∑ x ∈ S, ((μ x : ℝ) - ν x)) + (∑ x ∈ Sᶜ, ((μ x : ℝ) - ν x)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hμ, hν]
    ring
  have h1 : ∑ x ∈ S, ((μ x : ℝ) - ν x) ≤ ∑ x ∈ S, |(μ x : ℝ) - ν x| :=
    Finset.sum_le_sum fun x _ => le_abs_self _
  have h2 : -∑ x ∈ Sᶜ, ((μ x : ℝ) - ν x) ≤ ∑ x ∈ Sᶜ, |(μ x : ℝ) - ν x| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ => neg_le_abs _
  have h3 : (∑ x ∈ S, |(μ x : ℝ) - ν x|) + (∑ x ∈ Sᶜ, |(μ x : ℝ) - ν x|)
      = ∑ x, |(μ x : ℝ) - ν x| := Finset.sum_add_sum_compl S _
  rw [← Finset.sum_sub_distrib, htv]
  linarith

/-- Complement bookkeeping for `drift_concentration`: if the threshold `L`
is below the drift level, the event `{L ≤ midHeight}` carries almost all of
the chain's mass. -/
lemma event_mass_ge (n : ℕ) (hn : 2 ≤ n) (x₀ : DyckWordN n)
    (hx₀ : midHeight n x₀ = n) (t : ℕ) (ht : 1 ≤ t) (L : ℝ)
    (hL : L ≤ (n : ℝ) / 2 * (1 - 2 / (2 * (n : ℝ) - 1)) ^ t) :
    1 - Real.exp (-((n : ℝ) * (1 - 2 / (2 * (n : ℝ) - 1)) ^ (2 * t)) / 128) ≤
      ∑ y ∈ univ.filter (fun y => L ≤ (midHeight n y : ℝ)),
        (dist n (delta n x₀) t y : ℝ) := by
  have htot := sum_dist_delta_one n (by omega) x₀ t
  have hsplit := Finset.sum_filter_add_sum_filter_not univ
      (fun y => L ≤ (midHeight n y : ℝ)) (fun y => (dist n (delta n x₀) t y : ℝ))
  have hconc := drift_concentration n hn x₀ hx₀ t ht
  have hmono : ∑ y ∈ univ.filter (fun y => ¬ L ≤ (midHeight n y : ℝ)),
        (dist n (delta n x₀) t y : ℝ) ≤
      ∑ y ∈ univ.filter
          (fun y => (midHeight n y : ℝ) ≤ (n : ℝ) / 2 * (1 - 2 / (2 * (n : ℝ) - 1)) ^ t),
        (dist n (delta n x₀) t y : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ((not_le.mp hy).le).trans hL
    · exact_mod_cast dist_delta_nonneg n x₀ t y
  linarith [hmono.trans hconc]

/-- `exp(−2/(2n−3)) ≤ ρ = 1 − 2/(2n−1)`, via `exp(−y) ≤ 1/(1+y)`. -/
lemma exp_neg_le_rho (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-(2 / (2 * (n : ℝ) - 3))) ≤ 1 - 2 / (2 * (n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : (1 : ℝ) ≤ 2 * (n : ℝ) - 3 := by linarith
  set y : ℝ := 2 / (2 * (n : ℝ) - 3) with hy
  have hypos : 0 < y := by positivity
  have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h3 : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h1
  have h4 : 1 / (1 + y) = 1 - 2 / (2 * (n : ℝ) - 1) := by
    rw [hy]
    have hd0 : (2 * (n : ℝ) - 3) ≠ 0 := by linarith
    have hd1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
    field_simp
    ring
  linarith [h3, h4.le, h4.ge]

/-- Iterated: `exp(−2t/(2n−3)) ≤ ρ^t`. -/
lemma rho_pow_ge_exp (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    Real.exp (-(2 * (t : ℝ) / (2 * (n : ℝ) - 3))) ≤
      (1 - 2 / (2 * (n : ℝ) - 1)) ^ t := by
  have h := exp_neg_le_rho n hn
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h t
  rw [← Real.exp_nat_mul] at hpow
  refine le_trans (le_of_eq ?_) hpow
  congr 1
  ring

/-- Eventual smallness of the stationary tail bound
`(m+1)² · exp(−m^c/16) < 1/8`. -/
lemma eventually_poly_exp_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) + 1) ^ 2 * Real.exp (-((m : ℝ) ^ c) / 16) < 1 / 8 := by
  have hG : Tendsto (fun u : ℝ => 4 * (u ^ (2 / c) * Real.exp (-(1 / 16) * u)))
      atTop (nhds 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / c) (1 / 16)
      (by norm_num)).const_mul (4 : ℝ)
    simpa using this
  have hcomp : Tendsto
      (fun m : ℕ => 4 * (((m : ℝ) ^ c) ^ (2 / c) * Real.exp (-(1 / 16) * (m : ℝ) ^ c)))
      atTop (nhds 0) :=
    hG.comp ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)
  have hlt := hcomp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8)
  have hge := tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)
  filter_upwards [hlt, hge] with m hm1 hm2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hxs : ((m : ℝ) ^ c) ^ (2 / c) = ((m : ℝ) + 0) ^ 2 := by
    rw [← Real.rpow_mul hm0, mul_div_cancel₀ _ hc.ne', add_zero]
    exact_mod_cast Real.rpow_natCast (m : ℝ) 2
  have hexp_eq : -((m : ℝ) ^ c) / 16 = -(1 / 16) * (m : ℝ) ^ c := by ring
  have hdom : ((m : ℝ) + 1) ^ 2 * Real.exp (-((m : ℝ) ^ c) / 16)
      ≤ 4 * (((m : ℝ) ^ c) ^ (2 / c) * Real.exp (-(1 / 16) * (m : ℝ) ^ c)) := by
    rw [hexp_eq, hxs, add_zero, ← mul_assoc]
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
  exact lt_of_le_of_lt hdom hm1

/-- Eventual smallness of `exp(−m^c/K)`. -/
lemma eventually_exp_small (c : ℝ) (hc : 0 < c) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ m : ℕ in atTop, Real.exp (-((m : ℝ) ^ c) / K) < 1 / 8 := by
  have h1 : Tendsto (fun x : ℝ => x ^ c / K) atTop atTop :=
    (tendsto_rpow_atTop hc).atTop_div_const hK
  have h2 : Tendsto (fun m : ℕ => Real.exp (-((m : ℝ) ^ c / K))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (h1.comp tendsto_natCast_atTop_atTop))
  have h3 := h2.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8)
  filter_upwards [h3] with m hm
  rw [neg_div]
  exact hm

/-- Eventual lower bound `K ≤ m^c`. -/
lemma eventually_rpow_ge (c : ℝ) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ m : ℕ in atTop, K ≤ (m : ℝ) ^ c :=
  ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

/-- Eventual linear growth `b ≤ a·m` for `a > 0`. -/
lemma eventually_linear (a b : ℝ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, b ≤ a * (m : ℝ) :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually_ge_atTop b

/-- From `t ≤ (1/2 − ε)·n·log n` to the exponent bound feeding `rho_pow_ge_exp`. -/
lemma exponent_bound (n : ℕ) (ε ε' : ℝ) (h4ε : 4 * ε' ≤ ε) (hn3 : 3 ≤ n) (t : ℕ)
    (ht : (t : ℝ) ≤ (1 / 2 - ε) * n * Real.log n)
    (hF4 : 3 * (1 / 2 - 3 * ε') ≤ 2 * ε' * (n : ℝ)) :
    2 * (t : ℝ) / (2 * (n : ℝ) - 3) ≤ (1 / 2 - 3 * ε') * Real.log n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hd : (0 : ℝ) < 2 * (n : ℝ) - 3 := by linarith
  have hnl : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (by linarith) hlog
  have ht' : (t : ℝ) ≤ (1 / 2 - 4 * ε') * ((n : ℝ) * Real.log n) := by
    have h := mul_le_mul_of_nonneg_right
      (by linarith : (1 / 2 - ε) ≤ (1 / 2 - 4 * ε')) hnl
    calc (t : ℝ) ≤ (1 / 2 - ε) * n * Real.log n := ht
      _ = (1 / 2 - ε) * ((n : ℝ) * Real.log n) := by ring
      _ ≤ (1 / 2 - 4 * ε') * ((n : ℝ) * Real.log n) := h
  rw [div_le_iff₀ hd]
  have hprod : 0 ≤ Real.log n * (2 * ε' * (n : ℝ) - 3 * (1 / 2 - 3 * ε')) :=
    mul_nonneg hlog (by linarith)
  nlinarith [ht', hprod]

/-- `n^{−1/2+3ε'} ≤ ρ^t` under the exponent bound. -/
lemma rho_pow_lower (n : ℕ) (ε' : ℝ) (hn3 : 3 ≤ n) (t : ℕ)
    (hty : 2 * (t : ℝ) / (2 * (n : ℝ) - 3) ≤ (1 / 2 - 3 * ε') * Real.log n) :
    (n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε') ≤ (1 - 2 / (2 * (n : ℝ) - 1)) ^ t := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have h2 : Real.log n * (-(1 : ℝ) / 2 + 3 * ε')
      ≤ -(2 * (t : ℝ) / (2 * (n : ℝ) - 3)) := by nlinarith [hty]
  calc (n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε')
      = Real.exp (Real.log n * (-(1 : ℝ) / 2 + 3 * ε')) := Real.rpow_def_of_pos hnpos _
    _ ≤ Real.exp (-(2 * (t : ℝ) / (2 * (n : ℝ) - 3))) := Real.exp_le_exp.mpr h2
    _ ≤ _ := rho_pow_ge_exp n (by omega) t

/-- The threshold `L = n^{1/2+2ε'}` sits below the drift level `n/2·ρ^t`. -/
lemma L_le_drift (n : ℕ) (ε' : ℝ) (hn3 : 3 ≤ n) (t : ℕ)
    (hρt : (n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε') ≤ (1 - 2 / (2 * (n : ℝ) - 1)) ^ t)
    (hF5 : 2 ≤ (n : ℝ) ^ ε') :
    (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε')
      ≤ (n : ℝ) / 2 * (1 - 2 / (2 * (n : ℝ) - 1)) ^ t := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hL : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') := Real.rpow_pos_of_pos hnpos _
  have hsplit : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε')
      = (n : ℝ) ^ ((1 : ℝ) / 2 + 3 * ε') := by
    have h := Real.rpow_add hnpos 1 (-(1 : ℝ) / 2 + 3 * ε')
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have hmul : (n : ℝ) ^ ((1 : ℝ) / 2 + 3 * ε')
      = (n : ℝ) ^ ε' * (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') := by
    rw [← Real.rpow_add hnpos]
    congr 1
    ring
  have h2L : 2 * (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 * ε') := by
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hF5 hL.le
  calc (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε')
      ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 * ε') / 2 := by linarith
    _ = (n : ℝ) / 2 * (n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε') := by rw [← hsplit]; ring
    _ ≤ (n : ℝ) / 2 * (1 - 2 / (2 * (n : ℝ) - 1)) ^ t :=
        mul_le_mul_of_nonneg_left hρt (by positivity)

/-- Comparison of the concentration tail with the clean bound `exp(−n^{6ε'}/128)`. -/
lemma tail_exp_le (n : ℕ) (ε' : ℝ) (hn3 : 3 ≤ n) (t : ℕ)
    (hρt : (n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε') ≤ (1 - 2 / (2 * (n : ℝ) - 1)) ^ t) :
    Real.exp (-((n : ℝ) * (1 - 2 / (2 * (n : ℝ) - 1)) ^ (2 * t)) / 128) ≤
      Real.exp (-((n : ℝ) ^ (6 * ε')) / 128) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  apply Real.exp_le_exp.mpr
  have h1 : ((n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε')) ^ 2
      ≤ ((1 - 2 / (2 * (n : ℝ) - 1)) ^ t) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hnpos.le _) hρt 2
  have h2 : (1 - 2 / (2 * (n : ℝ) - 1)) ^ (2 * t)
      = ((1 - 2 / (2 * (n : ℝ) - 1)) ^ t) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm]
  have h3 : ((n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε')) ^ 2 = (n : ℝ) ^ (-(1 : ℝ) + 6 * ε') := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε')) 2,
      ← Real.rpow_mul hnpos.le]
    congr 1
    push_cast
    ring
  have h4 : (n : ℝ) ^ (6 * ε') = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) + 6 * ε') := by
    have h := Real.rpow_add hnpos 1 (-(1 : ℝ) + 6 * ε')
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have h5 : (n : ℝ) ^ (6 * ε') ≤ (n : ℝ) * (1 - 2 / (2 * (n : ℝ) - 1)) ^ (2 * t) := by
    rw [h4, h2, ← h3]
    exact mul_le_mul_of_nonneg_left h1 hnpos.le
  linarith

/-- At `t = 0` the event `{L ≤ midHeight}` has full mass when `x₀` is in it. -/
lemma delta_mass_one (n : ℕ) (x₀ : DyckWordN n) (L : ℝ)
    (hmem : L ≤ (midHeight n x₀ : ℝ)) :
    ∑ y ∈ univ.filter (fun y => L ≤ (midHeight n y : ℝ)),
      (dist n (delta n x₀) 0 y : ℝ) = 1 := by
  have hx₀S : x₀ ∈ univ.filter (fun y : DyckWordN n => L ≤ (midHeight n y : ℝ)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem
  simp only [dist, Function.iterate_zero, id_eq, delta]
  rw [Finset.sum_congr rfl fun y _ => by
    rw [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]]
  rw [Finset.sum_ite_eq' _ x₀ fun _ => (1 : ℝ), if_pos hx₀S]

/-- The event `{n^{1/2+2ε'} ≤ midHeight}` is small under the uniform measure. -/
lemma pi_mass_lt (n : ℕ) (ε' : ℝ) (hn1 : 1 ≤ n)
    (hF2 : ((n : ℝ) + 1) ^ 2 * Real.exp (-((n : ℝ) ^ (4 * ε')) / 16) < 1 / 8) :
    ∑ x ∈ univ.filter
        (fun y => (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') ≤ (midHeight n y : ℝ)),
      (pi' n x : ℝ) < 1 / 8 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set L : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') with hLdef
  have hLpos : 0 < L := Real.rpow_pos_of_pos hnpos _
  have h1 := stationary_midHeight_tail n L hLpos.le hn1
  have h2 := sum_pi'_filter n (univ.filter (fun y => L ≤ (midHeight n y : ℝ)))
  have h3 : -(L ^ 2) / (16 * (n : ℝ)) = -((n : ℝ) ^ (4 * ε')) / 16 := by
    have hL2 : L ^ 2 = (n : ℝ) * (n : ℝ) ^ (4 * ε') := by
      have ha := Real.rpow_add hnpos 1 (4 * ε')
      rw [Real.rpow_one] at ha
      rw [hLdef, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε')) 2,
        ← Real.rpow_mul hnpos.le, ← ha]
      congr 1
      push_cast
      ring
    rw [hL2, div_eq_div_iff (by positivity) (by norm_num : (16 : ℝ) ≠ 0)]
    ring
  rw [h2]
  rw [h3] at h1
  exact lt_of_le_of_lt h1 hF2

/-- **Lower bound**: for every `ε > 0`, `t_mix(1/4) ≥ (1/2 − ε)·n·log n`
for all large `n`. -/
theorem mixing_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x₀ : DyckWordN n, ∀ t : ℕ,
      (t : ℝ) ≤ (1 / 2 - ε) * n * Real.log n →
      (1 : ℚ) / 4 < tvDist n (dist n (delta n x₀) t) (pi' n) := by
  set ε' : ℝ := min ε (1 / 4) / 4 with hε'def
  have hε'pos : 0 < ε' := by
    rw [hε'def]
    exact div_pos (lt_min hε (by norm_num)) (by norm_num)
  have hε'le : ε' ≤ 1 / 16 := by
    rw [hε'def]
    have := min_le_right ε (1 / 4)
    linarith
  have h4ε : 4 * ε' ≤ ε := by
    rw [hε'def]
    have := min_le_left ε (1 / 4)
    linarith
  have hev :=
    (eventually_ge_atTop 3).and
      ((eventually_poly_exp_small (4 * ε') (by linarith)).and
        ((eventually_exp_small (6 * ε') (by linarith) 128 (by norm_num)).and
          ((eventually_linear (2 * ε') (3 * (1 / 2 - 3 * ε')) (by linarith)).and
            (eventually_rpow_ge ε' hε'pos 2))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn3, hF2, hF3, hF4, hF5⟩ := hN n hn
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  obtain ⟨x₀, hx₀⟩ := mountain_exists n hn1
  refine ⟨x₀, fun t ht => ?_⟩
  have hπ := pi_mass_lt n ε' hn1 hF2
  have hμ : 7 / 8 ≤ ∑ y ∈ univ.filter
      (fun y => (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') ≤ (midHeight n y : ℝ)),
      (dist n (delta n x₀) t y : ℝ) := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hmem : (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') ≤ (midHeight n x₀ : ℝ) := by
        rw [hx₀]
        push_cast
        calc (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε')
            ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
      rw [delta_mass_one n x₀ _ hmem]
      norm_num
    · have hty := exponent_bound n ε ε' h4ε hn3 t ht hF4
      have hρt := rho_pow_lower n ε' hn3 t hty
      have hLρ := L_le_drift n ε' hn3 t hρt hF5
      have hoff := event_mass_ge n hn2 x₀ hx₀ t htpos _ hLρ
      have htail := tail_exp_le n ε' hn3 t hρt
      linarith [hF3, hoff, htail]
  have htv := event_le_tvDist n (dist n (delta n x₀) t) (pi' n)
      (sum_dist_delta_one n hn1 x₀ t) (sum_pi'_eq_one n ⟨x₀⟩)
      (univ.filter (fun y => (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε') ≤ (midHeight n y : ℝ)))
  have hreal : ((1 / 4 : ℚ) : ℝ) < (tvDist n (dist n (delta n x₀) t) (pi' n) : ℝ) := by
    push_cast
    linarith [hπ, hμ, htv]
  exact_mod_cast hreal

end DyckCert
