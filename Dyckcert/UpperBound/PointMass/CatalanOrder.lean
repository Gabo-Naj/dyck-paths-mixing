import Dyckcert.UpperBound.PointMass.InitialEntropy

/-!
# The entropy of a point mass is of order `n`

§`sec:intro` of the paper notes that the entropy of a point mass relative to `π` is `log C_n`, which is
of order `n`. The upper bound `log C_n ≤ n log 4` is `ent_delta_le` (`eq:H0`). This file adds
the lower bound `log C_n ≥ n log 4 − log((2n+1)(n+1))`, from `4ⁿ ≤ (2n+1)·C(2n,n)` and
`(n+1)·C_n = C(2n,n)`.
-/

namespace DyckCert
namespace PointMass

open SectionTwelve SectionTwelveAssembly

/-- `4ⁿ ≤ (2n+1)(n+1)·C_n`. -/
theorem four_pow_le_catalan (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * (n + 1) * catalan n := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_central_binom n
  rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at h
  simpa [mul_assoc] using h

/-- The entropy of a point mass, `log C_n`, is of order `n`:
`n log 4 − log((2n+1)(n+1)) ≤ log C_n ≤ n log 4`. -/
theorem log_catalan_order_n (n : ℕ) (x₀ : DyckWordN n) :
    ent n (contDens n (deltaR n x₀) 0) = Real.log (catalan n) ∧
    (n : ℝ) * Real.log 4 - Real.log ((2 * n + 1) * (n + 1)) ≤ Real.log (catalan n) ∧
    Real.log (catalan n) ≤ (n : ℝ) * Real.log 4 := by
  obtain ⟨h1, h2⟩ := ent_delta_le n x₀
  refine ⟨h1, ?_, h2⟩
  have hc : (0 : ℝ) < catalan n := by
    have : 0 < (n + 1) * catalan n := by
      rw [succ_mul_catalan_eq_centralBinom]; exact Nat.centralBinom_pos n
    exact_mod_cast Nat.pos_of_mul_pos_left this
  have hab : (0 : ℝ) < (2 * n + 1) * (n + 1) := by positivity
  have h4 : ((4 : ℝ) ^ n) ≤ (2 * n + 1) * (n + 1) * catalan n := by
    exact_mod_cast four_pow_le_catalan n
  have hlog := Real.log_le_log (by positivity) h4
  rw [Real.log_pow, Real.log_mul hab.ne' hc.ne'] at hlog
  linarith

end PointMass
end DyckCert
