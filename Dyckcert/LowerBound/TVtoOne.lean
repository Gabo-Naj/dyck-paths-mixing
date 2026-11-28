/-
Full form of the paper's Proposition `prop:lower`.

* `mixing_lower_tv_one`: started from the mountain `UⁿDⁿ`, the total-variation
  distance at time `⌊(1/2 − ε) n log n⌋` tends to `1`.
* `mixing_lower_all_eps`: for every fixed `ε' ∈ (0,1)` and `ε > 0`,
  `t_mix(ε') > (1/2 − ε) n log n` for all large `n`.

The proof reuses the explicit estimates behind `mixing_lower`
(`Dyckcert/LowerBound/LowerAssembly.lean`): with `L = n^{1/2+2η}` and
`A = {H ≥ L}`, `P[X_t ∈ A] ≥ 1 − exp(−n^{6η}/128)` uniformly in
`t ≤ (1/2 − ε) n log n`, and `π(A) ≤ (n+1)² exp(−n^{4η}/16)`.
-/
import Dyckcert.LowerBound.LowerAssembly
namespace DyckCert

open Finset Filter

/-- The mountain word `UⁿDⁿ` (defined for every `n`; for `n = 0` it is the
empty word). -/
def mountainWord (n : ℕ) : DyckWordN n :=
  ⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩

/-- The mountain has midpoint height `n`. -/
lemma midHeight_mountainWord (n : ℕ) : midHeight n (mountainWord n) = n := by
  simp only [midHeight, mountainWord, height]
  have h1 := card_mountain_true n n
  have h2 := card_filter_lt_split (2 * n) n
    (fun i : Fin (2 * n) => decide ((i : ℕ) < n))
  omega

/-- Total variation between probability vectors is at most `1`. -/
lemma tvDist_le_one (n : ℕ) (μ ν : DyckWordN n → ℚ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hν0 : ∀ x, 0 ≤ ν x)
    (hμ : ∑ x, (μ x : ℝ) = 1) (hν : ∑ x, (ν x : ℝ) = 1) :
    (tvDist n μ ν : ℝ) ≤ 1 := by
  have htv : (tvDist n μ ν : ℝ) = (∑ x, |(μ x : ℝ) - (ν x : ℝ)|) / 2 := by
    simp only [tvDist]
    push_cast
    rfl
  have hle : ∑ x, |(μ x : ℝ) - (ν x : ℝ)| ≤ ∑ x, ((μ x : ℝ) + ν x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : (0 : ℝ) ≤ μ x := by exact_mod_cast hμ0 x
    have h2 : (0 : ℝ) ≤ ν x := by exact_mod_cast hν0 x
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, hμ, hν] at hle
  rw [htv]
  linarith

/-- `pi'` is nonnegative. -/
lemma pi'_nonneg (n : ℕ) (x : DyckWordN n) : 0 ≤ pi' n x := by
  simp only [pi']
  positivity

/-- The event `{n^{1/2+2η} ≤ midHeight}` has uniform mass at most
`(n+1)² exp(−n^{4η}/16)`. -/
lemma pi_mass_le (n : ℕ) (η : ℝ) (hn1 : 1 ≤ n) :
    ∑ x ∈ univ.filter
        (fun y => (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * η) ≤ (midHeight n y : ℝ)),
      (pi' n x : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (-((n : ℝ) ^ (4 * η)) / 16) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set L : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * η) with hLdef
  have hLpos : 0 < L := Real.rpow_pos_of_pos hnpos _
  have h1 := stationary_midHeight_tail n L hLpos.le hn1
  have h2 := sum_pi'_filter n (univ.filter (fun y => L ≤ (midHeight n y : ℝ)))
  have h3 : -(L ^ 2) / (16 * (n : ℝ)) = -((n : ℝ) ^ (4 * η)) / 16 := by
    have hL2 : L ^ 2 = (n : ℝ) * (n : ℝ) ^ (4 * η) := by
      have ha := Real.rpow_add hnpos 1 (4 * η)
      rw [Real.rpow_one] at ha
      rw [hLdef, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 * η)) 2,
        ← Real.rpow_mul hnpos.le, ← ha]
      congr 1
      push_cast
      ring
    rw [hL2, div_eq_div_iff (by positivity) (by norm_num : (16 : ℝ) ≠ 0)]
    ring
  rw [h2]
  rw [h3] at h1
  exact h1

/-- `exp(−m^c/K) → 0`. -/
lemma tendsto_exp_neg_rpow (c : ℝ) (hc : 0 < c) (K : ℝ) (hK : 0 < K) :
    Tendsto (fun m : ℕ => Real.exp (-((m : ℝ) ^ c) / K)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ c / K) atTop atTop :=
    (tendsto_rpow_atTop hc).atTop_div_const hK
  have h2 : Tendsto (fun m : ℕ => Real.exp (-((m : ℝ) ^ c / K))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (h1.comp tendsto_natCast_atTop_atTop))
  refine h2.congr fun m => ?_
  rw [neg_div]

/-- `(m+1)² exp(−m^c/16) → 0`. -/
lemma tendsto_poly_exp_neg_rpow (c : ℝ) (hc : 0 < c) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * Real.exp (-((m : ℝ) ^ c) / 16))
      atTop (nhds 0) := by
  have hG : Tendsto (fun u : ℝ => 4 * (u ^ (2 / c) * Real.exp (-(1 / 16) * u)))
      atTop (nhds 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / c) (1 / 16)
      (by norm_num)).const_mul (4 : ℝ)
    simpa using this
  have hcomp : Tendsto
      (fun m : ℕ => 4 * (((m : ℝ) ^ c) ^ (2 / c) * Real.exp (-(1 / 16) * (m : ℝ) ^ c)))
      atTop (nhds 0) :=
    hG.comp ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)
  have hdom : ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) + 1) ^ 2 * Real.exp (-((m : ℝ) ^ c) / 16)
        ≤ 4 * (((m : ℝ) ^ c) ^ (2 / c) * Real.exp (-(1 / 16) * (m : ℝ) ^ c)) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with m hm2
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
    have hxs : ((m : ℝ) ^ c) ^ (2 / c) = ((m : ℝ) + 0) ^ 2 := by
      rw [← Real.rpow_mul hm0, mul_div_cancel₀ _ hc.ne', add_zero]
      exact_mod_cast Real.rpow_natCast (m : ℝ) 2
    have hexp_eq : -((m : ℝ) ^ c) / 16 = -(1 / 16) * (m : ℝ) ^ c := by ring
    rw [hexp_eq, hxs, add_zero, ← mul_assoc]
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
  have hnn : ∀ᶠ m : ℕ in atTop,
      (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 * Real.exp (-((m : ℝ) ^ c) / 16) :=
    Eventually.of_forall fun m => by positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp hnn hdom

/-- The error term of the lower bound:
`exp(−n^{6η}/128) + (n+1)² exp(−n^{4η}/16)`. -/
noncomputable def lowerErr (η : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) ^ (6 * η)) / 128) +
    ((n : ℝ) + 1) ^ 2 * Real.exp (-((n : ℝ) ^ (4 * η)) / 16)

/-- `lowerErr η n → 0` for `η > 0`. -/
lemma tendsto_lowerErr (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => lowerErr η n) atTop (nhds 0) := by
  have h := (tendsto_exp_neg_rpow (6 * η) (by linarith) 128 (by norm_num)).add
    (tendsto_poly_exp_neg_rpow (4 * η) (by linarith))
  rw [add_zero] at h
  exact h

/-- **Uniform lower bound.** Under the explicit size conditions on `n`,
for every `t ≤ (1/2 − ε) n log n`, the chain started at the mountain has
`TV ≥ 1 − lowerErr η n`. -/
lemma tv_ge_one_sub_lowerErr (ε η : ℝ) (h4η : 4 * η ≤ ε) (hη : η ≤ 1 / 16)
    (n : ℕ) (hn3 : 3 ≤ n) (hF4 : 3 * (1 / 2 - 3 * η) ≤ 2 * η * (n : ℝ))
    (hF5 : 2 ≤ (n : ℝ) ^ η) (t : ℕ) (ht : (t : ℝ) ≤ (1 / 2 - ε) * n * Real.log n) :
    1 - lowerErr η n ≤ (tvDist n (dist n (delta n (mountainWord n)) t) (pi' n) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  set x₀ := mountainWord n with hx₀def
  have hx₀ : midHeight n x₀ = n := midHeight_mountainWord n
  have hπ := pi_mass_le n η hn1
  have hμ : 1 - Real.exp (-((n : ℝ) ^ (6 * η)) / 128) ≤ ∑ y ∈ univ.filter
      (fun y => (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * η) ≤ (midHeight n y : ℝ)),
      (dist n (delta n x₀) t y : ℝ) := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hmem : (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * η) ≤ (midHeight n x₀ : ℝ) := by
        rw [hx₀]
        push_cast
        calc (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * η)
            ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
      rw [delta_mass_one n x₀ _ hmem]
      linarith [Real.exp_pos (-((n : ℝ) ^ (6 * η)) / 128)]
    · have hty := exponent_bound n ε η h4η hn3 t ht hF4
      have hρt := rho_pow_lower n η hn3 t hty
      have hLρ := L_le_drift n η hn3 t hρt hF5
      have hoff := event_mass_ge n hn2 x₀ hx₀ t htpos _ hLρ
      have htail := tail_exp_le n η hn3 t hρt
      linarith [hoff, htail]
  have htv := event_le_tvDist n (dist n (delta n x₀) t) (pi' n)
      (sum_dist_delta_one n hn1 x₀ t) (sum_pi'_eq_one n ⟨x₀⟩)
      (univ.filter (fun y => (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * η) ≤ (midHeight n y : ℝ)))
  simp only [lowerErr]
  linarith [hπ, hμ, htv]

/-- The size conditions used by `tv_ge_one_sub_lowerErr` hold eventually. -/
lemma eventually_size_conditions (η : ℝ) (hη0 : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 3 * (1 / 2 - 3 * η) ≤ 2 * η * (n : ℝ) ∧
      2 ≤ (n : ℝ) ^ η :=
  (eventually_ge_atTop 3).and
    ((eventually_linear (2 * η) (3 * (1 / 2 - 3 * η)) (by linarith)).and
      (eventually_rpow_ge η hη0 2))

/-- The TV distance from the mountain is at most `1`. -/
lemma tv_mountain_le_one (n : ℕ) (hn1 : 1 ≤ n) (t : ℕ) :
    (tvDist n (dist n (delta n (mountainWord n)) t) (pi' n) : ℝ) ≤ 1 :=
  tvDist_le_one n _ _ (dist_delta_nonneg n _ t) (pi'_nonneg n)
    (sum_dist_delta_one n hn1 _ t) (sum_pi'_eq_one n ⟨mountainWord n⟩)

/-- The auxiliary exponent `η = min ε (1/4) / 4` and its properties. -/
lemma aux_eta (ε : ℝ) (hε : 0 < ε) :
    0 < min ε (1 / 4) / 4 ∧ min ε (1 / 4) / 4 ≤ 1 / 16 ∧ 4 * (min ε (1 / 4) / 4) ≤ ε := by
  have h1 := min_le_left ε (1 / 4)
  have h2 := min_le_right ε (1 / 4)
  have h3 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  refine ⟨by positivity, by linarith, by linarith⟩

/-- **Proposition `prop:lower`, first part.** For `ε ∈ (0, 1/2)` and
`t(n) = ⌊(1/2 − ε) n log n⌋`, started from the mountain `UⁿDⁿ`,
`‖P[X_{t(n)} ∈ ·] − π‖_TV → 1`. -/
theorem mixing_lower_tv_one (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Filter.Tendsto (fun n : ℕ => ((tvDist n (dist n (delta n (mountainWord n))
        ⌊(1 / 2 - ε) * n * Real.log n⌋₊) (pi' n) : ℚ) : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨hη0, hηle, h4η⟩ := aux_eta ε hε
  set η : ℝ := min ε (1 / 4) / 4
  have hlow : Tendsto (fun n : ℕ => 1 - lowerErr η n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_lowerErr η hη0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_size_conditions η hη0] with n hn
    obtain ⟨hn3, hF4, hF5⟩ := hn
    refine tv_ge_one_sub_lowerErr ε η h4η hηle n hn3 hF4 hF5 _ (Nat.floor_le ?_)
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hlog
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact tv_mountain_le_one n hn _

/-- **Proposition `prop:lower`, consequence.** For every fixed `ε' ∈ (0,1)`
and every `ε > 0`, for all large `n` there is a start (the mountain) from
which `TV > ε'` at every time `t ≤ (1/2 − ε) n log n`; i.e.
`t_mix(ε') > (1/2 − ε) n log n`, so `t_mix(ε') ≥ (1/2 − o(1)) n log n`. -/
theorem mixing_lower_all_eps (ε' : ℝ) (h0 : 0 < ε') (h1 : ε' < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x₀ : DyckWordN n, ∀ t : ℕ,
      (t : ℝ) ≤ (1 / 2 - ε) * n * Real.log n →
      (ε' : ℝ) < tvDist n (dist n (delta n x₀) t) (pi' n) := by
  obtain ⟨hη0, hηle, h4η⟩ := aux_eta ε hε
  set η : ℝ := min ε (1 / 4) / 4
  have hsmall := (tendsto_lowerErr η hη0).eventually_lt_const
    (show (0 : ℝ) < 1 - ε' by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_size_conditions η hη0).and hsmall)
  refine ⟨N, fun n hn => ⟨mountainWord n, fun t ht => ?_⟩⟩
  obtain ⟨⟨hn3, hF4, hF5⟩, hlt⟩ := hN n hn
  have h := tv_ge_one_sub_lowerErr ε η h4η hηle n hn3 hF4 hF5 t ht
  linarith

end DyckCert
