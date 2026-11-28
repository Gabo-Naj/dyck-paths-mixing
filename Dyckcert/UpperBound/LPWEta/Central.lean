/-
LPW Lemma 20.4, Stirling step at the centre: `P{Ψ + m = 2m} ≥ (39/40) P{Y = 2m}` for large `m`.

With `s n := Stirling.stirlingSeq n = n! / (√(2n) (n/e)ⁿ)`:
`P{Ψ = m}² = 1 / (2m s(m)²)`, `P{Y = 2m}² = s(4m)² / (2m s(2m)⁴) ≤ 1 / (2π m)`,
so the ratio is `≥ √π / s(m) → 1`.
-/
import Dyckcert.UpperBound.LPWEta.Reduce
namespace DyckCert
namespace LPW

open Finset Real

lemma stirlingSeq_pos {n : ℕ} (hn : n ≠ 0) : 0 < Stirling.stirlingSeq n :=
  lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn)

/-- `n!² = s(n)² · 2n · ((n/e)ⁿ)²`. -/
lemma fact_sq {n : ℕ} (hn : n ≠ 0) :
    ((n.factorial : ℕ) : ℝ) ^ 2
      = Stirling.stirlingSeq n ^ 2 * (2 * n) * ((n / exp 1) ^ n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Stirling.stirlingSeq
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have : (0 : ℝ) < (n / exp 1) ^ n := by positivity
  field_simp

/-- `P{Poisson(m) = m}² · s(m)² · 2m = 1`. -/
lemma poi_self_sq {m : ℕ} (hm : m ≠ 0) :
    poi m m ^ 2 * (Stirling.stirlingSeq m ^ 2 * (2 * m)) = 1 := by
  have hF := fact_sq hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hs := stirlingSeq_pos hm
  unfold poi
  rw [div_pow, mul_pow, hF, div_pow (m : ℝ) (exp 1) m, Real.exp_one_pow, Real.exp_neg]
  have he : (0 : ℝ) < exp m := exp_pos _
  field_simp

/-- `(C(2n,n)/4ⁿ)² · s(n)⁴ · n = s(2n)²`. -/
lemma cb_sq {n : ℕ} (hn : n ≠ 0) :
    (((2 * n).choose n : ℕ) / (4 : ℝ) ^ n) ^ 2 * (Stirling.stirlingSeq n ^ 4 * n)
      = Stirling.stirlingSeq (2 * n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h2n : 2 * n ≠ 0 := by omega
  have hC : (((2 * n).choose n : ℕ) : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ)
      = ((2 * n).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at this
    exact_mod_cast this
  have hFn := fact_sq hn
  have hF2 := fact_sq h2n
  set X := ((n : ℝ) / exp 1) ^ n with hX
  have hX2 : (((2 * n : ℕ) : ℝ) / exp 1) ^ (2 * n) = 4 ^ n * X ^ 2 := by
    have h2 : (((2 * n : ℕ) : ℝ) / exp 1) = 2 * ((n : ℝ) / exp 1) := by push_cast; ring
    rw [hX, ← pow_mul, h2, mul_pow, pow_mul (2 : ℝ) 2 n, mul_comm n 2]
    norm_num
  rw [hX2] at hF2
  have key : (((2 * n).choose n : ℕ) : ℝ) ^ 2 * ((n.factorial : ℝ) ^ 2) ^ 2
      = ((2 * n).factorial : ℝ) ^ 2 := by rw [← hC]; ring
  rw [hFn, hF2] at key
  have hXp : 0 < X := by positivity
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  rw [div_pow]
  field_simp
  push_cast at key
  have hne : (4 * (n : ℝ) * X ^ 4) ≠ 0 := by positivity
  apply mul_right_cancel₀ hne
  linear_combination key

/-- `s(2n) ≤ s(n)` for `n ≥ 1` (antitonicity of the Stirling sequence). -/
lemma stirlingSeq_two_mul_le {n : ℕ} (hn : n ≠ 0) :
    Stirling.stirlingSeq (2 * n) ≤ Stirling.stirlingSeq n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := Stirling.stirlingSeq'_antitone (show a ≤ 2 * a + 1 by omega)
  simp only [Function.comp] at h
  rw [show 2 * a.succ = (2 * a + 1).succ by omega]
  exact h

/-- `P{Y = 2m}² · π · 2m ≤ 1` for `Y ~ Binomial(4m, 1/2)`, `m ≥ 1`. -/
lemma binHalf_center_sq {m : ℕ} (hm : m ≠ 0) :
    binHalf (4 * m) (2 * m) ^ 2 * (π * (2 * m)) ≤ 1 := by
  have h2m : 2 * m ≠ 0 := by omega
  have hb : binHalf (4 * m) (2 * m) = (((2 * (2 * m)).choose (2 * m) : ℕ) / (4 : ℝ) ^ (2 * m)) := by
    unfold binHalf
    rw [show 2 * (2 * m) = 4 * m by ring, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * (2 * m) = 4 * m by ring]
  have hc := cb_sq h2m
  rw [← hb] at hc
  have hs := stirlingSeq_pos h2m
  have hs4 := stirlingSeq_pos (show 2 * (2 * m) ≠ 0 by omega)
  have hle := stirlingSeq_two_mul_le h2m
  have hpi : √π ≤ Stirling.stirlingSeq (2 * m) := Stirling.sqrt_pi_le_stirlingSeq h2m
  have hpi2 : π ≤ Stirling.stirlingSeq (2 * m) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg π) hpi 2
    rwa [Real.sq_sqrt Real.pi_pos.le] at this
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  set b := binHalf (4 * m) (2 * m)
  set s := Stirling.stirlingSeq (2 * m)
  set t := Stirling.stirlingSeq (2 * (2 * m))
  push_cast at hc
  -- `b² s⁴ (2m) = t² ≤ s²`, so `b² s² (2m) ≤ 1`, and `π ≤ s²`.
  have h1 : b ^ 2 * s ^ 2 * (2 * m) ≤ 1 := by
    have ht : t ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs4.le hle 2
    have : b ^ 2 * s ^ 2 * (2 * m) * s ^ 2 ≤ 1 * s ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  calc b ^ 2 * (π * (2 * m)) = (b ^ 2 * (2 * m)) * π := by ring
    _ ≤ (b ^ 2 * (2 * m)) * s ^ 2 := mul_le_mul_of_nonneg_left hpi2 (by positivity)
    _ = b ^ 2 * s ^ 2 * (2 * m) := by ring
    _ ≤ 1 := h1

/-- **Central constant.** For all large `m`, `P{Ψ + m = 2m} ≥ (39/40) P{Y = 2m}`
(Stirling: `s(m) → √π`). -/
theorem central_const :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (39 / 40 : ℝ) * binHalf (4 * m) (2 * m) ≤ poi m m := by
  have ht := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlt : √π < (40 / 39) * √π := by
    have := Real.sqrt_pos.2 Real.pi_pos; linarith
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hlt)
  refine ⟨max M 1, fun m hm => ?_⟩
  have hm0 : m ≠ 0 := by have := le_max_right M 1; omega
  have hsm := hM m (le_trans (le_max_left _ _) hm)
  have hs := stirlingSeq_pos hm0
  have hp := poi_self_sq hm0
  have hb := binHalf_center_sq hm0
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hp0 : 0 ≤ poi m m := poi_nonneg (Nat.cast_nonneg m) m
  have hb0 : 0 ≤ binHalf (4 * m) (2 * m) := binHalf_nonneg _ _
  set p := poi m m
  set b := binHalf (4 * m) (2 * m)
  set s := Stirling.stirlingSeq m
  have hs2 : s ^ 2 ≤ (40 / 39) ^ 2 * π := by
    have := pow_le_pow_left₀ hs.le hsm.le 2
    rwa [mul_pow, Real.sq_sqrt Real.pi_pos.le] at this
  have key : ((39 / 40) * b) ^ 2 ≤ p ^ 2 := by
    have hu : 0 < s ^ 2 * (2 * m) := by positivity
    have h1 : ((39 / 40) * b) ^ 2 * (s ^ 2 * (2 * m))
        ≤ ((39 / 40) * b) ^ 2 * ((40 / 39) ^ 2 * π * (2 * m)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have h2 : ((39 / 40) * b) ^ 2 * ((40 / 39) ^ 2 * π * (2 * m)) = b ^ 2 * (π * (2 * m)) := by
      ring
    have h3 : ((39 / 40) * b) ^ 2 * (s ^ 2 * (2 * m)) ≤ p ^ 2 * (s ^ 2 * (2 * m)) := by
      rw [hp]; linarith
    exact le_of_mul_le_mul_right h3 hu
  nlinarith

end LPW
end DyckCert
