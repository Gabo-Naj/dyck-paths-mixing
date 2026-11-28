/-
The mixing upper bound of Theorem `thm:main` with the spectral-gap input as a
*hypothesis*: any linear lower bound `gap(L_n) ≥ n/45` suffices (paper
§`sec:intro`, Step 4: "any linear lower bound on the gap of `L_n` is
sufficient").  `mixing_upper_main` (`Dyckcert/Core.lean`) supplies it from the
`n/12` bound `gap_lower_n12` via `gap45_of_linear`.

The proof combines the defective MLSI (`UpperAssembly.defective_MLSI_of`), the
continuous-time bound from a point mass (`contMixing_delta_of`), the
lazy/continuous comparison (`LazyContinuousComparison`) at one time `m`, and
monotonicity of total variation along the chain (`tvDist_dist_pi_le`).
-/
import Dyckcert.UpperBound.SectionTwelveAssembly
import Dyckcert.SpectralGap.GapAssembly
namespace DyckCert
namespace SectionTwelveAssembly

open Finset
open SectionTwelve

/-- **Theorem `thm:main` (upper bound)** from the one-sided factorization
`CGMFactorization`, the lazy/continuous comparison and any linear gap bound. -/
theorem mixing_upper_of_gap (hCGM : UpperAssembly.CGMFactorization)
    (hgap : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
      (n : ℝ) / 45 * ∑ x, f x ^ 2 ≤
        ∑ x, ∑ y, if (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) then
          (f x - f y) ^ 2 / 2 else 0)
    (hLPW : LazyContinuousComparison) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ,
      C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ (t : ℝ) →
      ∀ x₀ : DyckWordN n, (tvDist n (dist n (delta n x₀) t) (pi' n) : ℝ) ≤ 1 / 4 := by
  obtain ⟨C₁, hC₁, hmlsi⟩ := UpperAssembly.defective_MLSI_of hCGM
  obtain ⟨C, hC, hcont⟩ := contMixing_delta_of C₁ hC₁ hmlsi hgap
  obtain ⟨m₀, hm₀⟩ := hLPW
  have hm₀R : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
  refine ⟨4 * C + m₀ + 1, by linarith, ?_⟩
  intro n hn t hT x₀
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := one_le_log_en n hn
  have hnL2 : (2 : ℝ) ≤ (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
    nlinarith [hnR, hL1]
  have hCnL : (0 : ℝ) < 4 * C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ,
      m = m₀ + ⌈4 * C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ))⌉₊ := ⟨_, rfl⟩
  have hm₀le : m₀ ≤ m := by rw [hmdef]; exact Nat.le_add_right _ _
  have hceil : 4 * C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ (m : ℝ) := by
    rw [hmdef]
    push_cast
    linarith [Nat.le_ceil (4 * C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)))]
  have hceilq : C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ (m : ℝ) / 4 := by
    linarith
  have hceil2 : (m : ℝ)
      < (m₀ : ℝ) + (4 * C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) + 1) := by
    rw [hmdef]
    push_cast
    linarith [Nat.ceil_lt_add_one hCnL.le]
  have hprod : (m₀ : ℝ) * 2
      ≤ (m₀ : ℝ) * ((n : ℝ) * Real.log (Real.exp 1 * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hnL2 hm₀R
  have hmt : m ≤ t := by
    have hR : (m : ℝ) ≤ (t : ℝ) := by nlinarith [hT, hceil2, hprod, hnL2, hm₀R]
    exact_mod_cast hR
  have hcont' := hcont n hn x₀ ((m : ℝ) / 4) hceilq
  have hlpw := hm₀ n hn (fun x => lazy_lt_half n hn1 x) x₀ m hm₀le
  have hstep : (tvDist n (dist n (delta n x₀) m) (pi' n) : ℝ) ≤ 1 / 4 := by
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, t = m + s := ⟨t - m, by omega⟩
  have hmono := tvDist_dist_pi_le n hn1 (delta n x₀) m s
  rw [← hs] at hmono
  have hmonoR : (tvDist n (dist n (delta n x₀) t) (pi' n) : ℝ)
      ≤ (tvDist n (dist n (delta n x₀) m) (pi' n) : ℝ) := by exact_mod_cast hmono
  linarith

end SectionTwelveAssembly

/-- A gap bound `c·n·‖f‖² ≤ dirich` with `c ≥ 1/45` gives the `n/45` input of
`mixing_upper_of_gap`. -/
theorem gap45_of_linear (c : ℝ) (hc : 1 / 45 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
      c * (n : ℝ) * nrm2 n f ≤ dirich n f) :
    ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
      (n : ℝ) / 45 * ∑ x, f x ^ 2 ≤
        ∑ x, ∑ y, if (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) then
          (f x - f y) ^ 2 / 2 else 0 := by
  intro n hn f h0
  rw [← dirich_eq_inline n f]
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 := h n hn f h0
  have hle : (n : ℝ) / 45 ≤ c * n := by nlinarith
  calc (n : ℝ) / 45 * ∑ x, f x ^ 2 = (n : ℝ) / 45 * nrm2 n f := rfl
    _ ≤ c * n * nrm2 n f := mul_le_mul_of_nonneg_right hle (nrm2_nonneg n f)
    _ ≤ dirich n f := h2

end DyckCert
