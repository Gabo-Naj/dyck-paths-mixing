/-
Paper §`sec:mixing`, eq. `H0`:

  "Start from a point mass, so that `H(f_0) = log C_n ≤ n log 4`."

`C_n` is the number of Dyck words of semilength `n` (the Catalan number), and
the point-mass density is `f_0 = δ_{x₀}/π`, which vanishes off `x₀`; the
entropy uses the convention `0 log 0 = 0` (Mathlib's `Real.log 0 = 0`).
-/
import Dyckcert.UpperBound.PointMass.Entropy
namespace DyckCert
namespace PointMass

open Finset SectionTwelve SectionTwelveAssembly

/-- The initial density of a point mass is `f₀ = δ_{x₀}/π`. -/
lemma contDens_delta_zero (n : ℕ) (x₀ : DyckWordN n) :
    contDens n (deltaR n x₀) 0 = fun y => deltaR n x₀ y / piR n y := by
  funext y
  unfold contDens
  rw [SectionTwelve.contDist_zero, piR_apply, div_inv_eq_mul]

lemma contDens_delta_zero_apply (n : ℕ) (x₀ y : DyckWordN n) :
    contDens n (deltaR n x₀) 0 y
      = if y = x₀ then (Fintype.card (DyckWordN n) : ℝ) else 0 := by
  unfold contDens
  rw [SectionTwelve.contDist_zero, deltaR_apply]
  split_ifs <;> simp

/-- **Eq. `H0`, equality part**: the entropy of the point-mass density
`f₀ = δ_{x₀}/π` is `log |Ω_n|`. -/
theorem ent_delta (n : ℕ) (x₀ : DyckWordN n) :
    ent n (contDens n (deltaR n x₀) 0) = Real.log (Fintype.card (DyckWordN n)) := by
  set M : ℝ := (Fintype.card (DyckWordN n) : ℝ) with hMdef
  have hM : 0 < M := card_pos_real n
  have hf := contDens_delta_zero_apply n x₀
  have havg : avgOn n univ (contDens n (deltaR n x₀) 0) = 1 := by
    unfold avgOn
    rw [Finset.card_univ, sum_congr rfl (fun y _ => hf y)]
    simp only [Finset.sum_ite_eq', mem_univ, if_true]
    exact div_self hM.ne'
  unfold ent entOn
  rw [havg, Real.log_one, mul_zero, sub_zero]
  unfold avgOn
  rw [Finset.card_univ]
  have hterm : ∀ y, contDens n (deltaR n x₀) 0 y * Real.log (contDens n (deltaR n x₀) 0 y)
      = if y = x₀ then M * Real.log M else 0 := by
    intro y
    rw [hf y]
    split_ifs
    · rfl
    · simp
  rw [sum_congr rfl (fun y _ => hterm y)]
  simp only [Finset.sum_ite_eq', mem_univ, if_true]
  change M * Real.log M / M = Real.log M
  field_simp

/-- **Eq. `H0`, equality part, with `C_n`**: `H(δ_{x₀}/π) = log C_n`, where
`C_n = catalan n` is the number of Dyck words. -/
theorem ent_delta_catalan (n : ℕ) (x₀ : DyckWordN n) :
    ent n (contDens n (deltaR n x₀) 0) = Real.log (catalan n) := by
  rw [ent_delta, Bridge.card_dyckWordN]

/-- `log C_n ≤ n log 4`. -/
theorem log_catalan_le (n : ℕ) : Real.log (catalan n) ≤ (n : ℝ) * Real.log 4 := by
  have hpos : (0 : ℝ) < (catalan n : ℝ) := by
    rw [← Bridge.card_dyckWordN]; exact card_pos_real n
  have hle : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by
    rw [← Bridge.card_dyckWordN]
    have h := UpperAssembly.card_le_pow n
    have h' : ((Fintype.card (DyckWordN n) : ℕ) : ℝ) ≤ ((2 ^ (2 * n) : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [show (4 : ℝ) ^ n = ((2 ^ (2 * n) : ℕ) : ℝ) by push_cast; rw [pow_mul]; norm_num]
    exact h'
  calc Real.log (catalan n) ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]

/-- **Eq. `H0`** (paper §`sec:mixing`): starting from a point mass,
`H(f₀) = log C_n ≤ n log 4`. -/
theorem ent_delta_le (n : ℕ) (x₀ : DyckWordN n) :
    ent n (contDens n (deltaR n x₀) 0) = Real.log (catalan n) ∧
      Real.log (catalan n) ≤ (n : ℝ) * Real.log 4 :=
  ⟨ent_delta_catalan n x₀, log_catalan_le n⟩

/-- Entropy bound for NONNEGATIVE densities (zeros allowed):
`H(f) ≤ log |Ω_n|`. (`UpperAssembly.ent_le` needs `f > 0`.) -/
theorem ent_le_log_card_of_nonneg (n : ℕ) (f : DyckWordN n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hnorm : avgOn n univ f = 1) : ent n f ≤ Real.log (Fintype.card (DyckWordN n)) := by
  set M : ℝ := (Fintype.card (DyckWordN n) : ℝ) with hMdef
  have hM : 0 < M := card_pos_real n
  have h1 : (∑ x, f x) / M = 1 := by
    unfold avgOn at hnorm
    rw [Finset.card_univ] at hnorm
    exact hnorm
  have hsum : ∑ x, f x = M := (div_eq_one_iff_eq hM.ne').1 h1
  have hpt : ∀ x, f x * Real.log (f x) ≤ f x * Real.log M := by
    intro x
    rcases (hf x).lt_or_eq with hpos | hzero
    · have hle : f x ≤ M := by
        rw [← hsum]
        exact Finset.single_le_sum (fun y _ => hf y) (mem_univ x)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) hpos.le
    · rw [← hzero]; simp
  have hS : ∑ x, f x * Real.log (f x) ≤ M * Real.log M := by
    calc ∑ x, f x * Real.log (f x) ≤ ∑ x, f x * Real.log M := sum_le_sum fun x _ => hpt x
      _ = M * Real.log M := by rw [← sum_mul, hsum]
  have hent : ent n f = (∑ x, f x * Real.log (f x)) / M := by
    unfold ent entOn
    rw [hnorm, Real.log_one, mul_zero, sub_zero]
    simp only [avgOn, Finset.card_univ, hMdef]
  rw [hent, div_le_iff₀ hM]
  linarith [mul_comm M (Real.log M)]

end PointMass
end DyckCert
