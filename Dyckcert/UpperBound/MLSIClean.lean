/-
Paper Proposition `prop:mlsi` (Defective MLSI), both displayed conclusions:

* eq. (mlsi): `D_n(f) ≥ c n H(f) − C n log(en)` for every strictly positive density `f`,
  here for EVERY `n` (the existing `UpperAssembly.defective_MLSI_of` has `2 ≤ n`; the cases
  `n ≤ 1` are trivial and absorbed into the constant);
* eq. (mlsiclean): for every sufficiently large absolute `A` there is an absolute `c' > 0`
  with `D_n(f) ≥ c' n H(f)` whenever `H(f) ≥ A log(en)`.

As for `defective_MLSI_of`, the only hypothesis is the Cryan–Guo–Mousa one-sided entropy
factorization `UpperAssembly.CGMFactorization`. Here `H(f) = ent n f` (entropy under the
uniform law `π`) and `D_n(f) = diss n f = (1/M) ∑_{edges} Ψ(f x, f y)`.
-/
import Dyckcert.UpperBound.UpperAssembly
namespace DyckCert
namespace MLSIClean

open Finset UpperAssembly

/-- `log(en) ≥ 0` for every `n` (for `n = 0`, Lean's `log 0 = 0`). -/
lemma log_en_nonneg (n : ℕ) : 0 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    have := Real.log_nonneg hn1
    linarith

/-- The defective MLSI (paper eq. (mlsi), with `c = 1/32`) for EVERY `n ≥ 0`, with a
constant `C ≥ 1`; conditional on `CGMFactorization` only. -/
theorem defective_MLSI_all (hCGM : CGMFactorization) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C * n * Real.log (Real.exp 1 * n) ≤ diss n f := by
  obtain ⟨C, hC0, hC⟩ := defective_MLSI_of hCGM
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro n f hf hnorm
  have hL := log_en_nonneg n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd := diss_nonneg n f hf
  have hnL : 0 ≤ (n : ℝ) * Real.log (Real.exp 1 * n) := mul_nonneg hn0 hL
  by_cases hn : 2 ≤ n
  · have h := hC n hn f hf hnorm
    have hmax : C * n * Real.log (Real.exp 1 * n) ≤ max C 1 * n * Real.log (Real.exp 1 * n) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnL
    linarith
  · -- `n ≤ 1`: `H(f) ≤ 2n log 2 ≤ 2`, so the left side is `≤ 0`
    have hent := ent_le n f hf hnorm
    have hn1 : (n : ℝ) ≤ 1 := by
      have : n ≤ 1 := by omega
      exact_mod_cast this
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero, sub_zero]
      exact hd
    · have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have hneq : (n : ℝ) = 1 := le_antisymm hn1 hn1'
      rw [hneq] at hent ⊢
      have hL1 : Real.log (Real.exp 1 * 1) = 1 := by rw [mul_one, Real.log_exp]
      rw [hL1]
      have hM : 1 ≤ max C 1 := le_max_right _ _
      nlinarith

/-- **Paper eq. (mlsiclean)** (Proposition `prop:mlsi`, "in particular" clause): there are
absolute constants `A₀ > 0` and `c' > 0` such that for every `A ≥ A₀`, every `n` and every
strictly positive density `f` on `D_n`, `H(f) ≥ A log(en)` implies `D_n(f) ≥ c' n H(f)`.
Conditional on `CGMFactorization` only (the same hypothesis as `defective_MLSI_of`). -/
theorem mlsi_clean_of (hCGM : CGMFactorization) :
    ∃ A₀ c' : ℝ, 0 < A₀ ∧ 0 < c' ∧ ∀ A : ℝ, A₀ ≤ A → ∀ n : ℕ, ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      A * Real.log (Real.exp 1 * n) ≤ ent n f →
      c' * n * ent n f ≤ diss n f := by
  obtain ⟨C, hC1, hC⟩ := defective_MLSI_all hCGM
  refine ⟨64 * C, 1 / 64, by linarith, by norm_num, ?_⟩
  intro A hA n f hf hnorm hH
  have hL := log_en_nonneg n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := hC n f hf hnorm
  -- `C log(en) ≤ (A/64) log(en) ≤ H/64`
  have h1 : 64 * C * Real.log (Real.exp 1 * n) ≤ A * Real.log (Real.exp 1 * n) :=
    mul_le_mul_of_nonneg_right hA hL
  have h2 : C * Real.log (Real.exp 1 * n) ≤ ent n f / 64 := by linarith
  have h3 : (n : ℝ) * (C * Real.log (Real.exp 1 * n)) ≤ (n : ℝ) * (ent n f / 64) :=
    mul_le_mul_of_nonneg_left h2 hn0
  have e1 : C * n * Real.log (Real.exp 1 * n) = (n : ℝ) * (C * Real.log (Real.exp 1 * n)) := by
    ring
  have e2 : (1 : ℝ) / 64 * n * ent n f = (n : ℝ) / 32 * ent n f - (n : ℝ) * (ent n f / 64) := by
    ring
  rw [e2]
  linarith

/-- Both conclusions of Proposition `prop:mlsi` together (eqs. (mlsi) and (mlsiclean)),
with `c = 1/32`, conditional on `CGMFactorization` only. -/
theorem prop_mlsi_of (hCGM : CGMFactorization) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C * n * Real.log (Real.exp 1 * n) ≤ diss n f) ∧
    (∃ A₀ c' : ℝ, 0 < A₀ ∧ 0 < c' ∧ ∀ A : ℝ, A₀ ≤ A → ∀ n : ℕ, ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      A * Real.log (Real.exp 1 * n) ≤ ent n f →
      c' * n * ent n f ≤ diss n f) := by
  refine ⟨?_, mlsi_clean_of hCGM⟩
  obtain ⟨C, hC1, hC⟩ := defective_MLSI_all hCGM
  exact ⟨C, by linarith, hC⟩

end MLSIClean
end DyckCert
