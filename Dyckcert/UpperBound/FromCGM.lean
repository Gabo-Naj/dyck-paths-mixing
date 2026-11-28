import Dyckcert.UpperBound.Steps

/-!
# Upper-bound steps with the CGM contraction as hypothesis

Several upper-bound results are proved from `UpperAssembly.CGMFactorization`, the
one-sided factorization of Proposition `prop:oneside`, which
`OneSided.cgmFactorization_of_abstract` derives from the Cryan–Guo–Mousa contraction
`OneSided.CGMContraction`. The theorems below restate them with `CGMContraction` itself
as the hypothesis, as in the paper. The file also records the bound in `eq:qN`.
-/

namespace DyckCert
namespace PaperSteps

open Finset OneSided UpperAssembly

/-- `eq:onesideD`: the one-sided factorization, revealing from the right end. -/
theorem onesideD (hCGM : CGMContraction) (n : ℕ) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 < f x) :
    ∑ s ∈ range n, entCond n (suffixKey n s) f ≤ diss n f :=
  oneSided_factorization_right_of_CGM (cgmFactorization_of_abstract hCGM) n f hf

/-- `eq:mlsi`: the defective MLSI `D_n(f) ≥ c n H(f) − C n log(en)`, with `c = 1/32`,
for every `n`. -/
theorem defective_mlsi (hCGM : CGMContraction) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C * n * Real.log (Real.exp 1 * n) ≤ diss n f :=
  MLSIClean.defective_MLSI_all (cgmFactorization_of_abstract hCGM)

/-- `eq:mlsiclean`: for every large enough `A`, `H(f) ≥ A log(en)` implies
`D_n(f) ≥ c' n H(f)`. -/
theorem mlsi_clean (hCGM : CGMContraction) :
    ∃ A₀ c' : ℝ, 0 < A₀ ∧ 0 < c' ∧ ∀ A : ℝ, A₀ ≤ A → ∀ n : ℕ, ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      A * Real.log (Real.exp 1 * n) ≤ ent n f →
      c' * n * ent n f ≤ diss n f :=
  MLSIClean.mlsi_clean_of (cgmFactorization_of_abstract hCGM)

/-- Proposition `prop:mlsi`: both parts. -/
theorem prop_mlsi (hCGM : CGMContraction) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C * n * Real.log (Real.exp 1 * n) ≤ diss n f) ∧
    (∃ A₀ c' : ℝ, 0 < A₀ ∧ 0 < c' ∧ ∀ A : ℝ, A₀ ≤ A → ∀ n : ℕ, ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      A * Real.log (Real.exp 1 * n) ≤ ent n f →
      c' * n * ent n f ≤ diss n f) :=
  MLSIClean.prop_mlsi_of (cgmFactorization_of_abstract hCGM)

/-- `eq:qN`: with `m = ⌊n/8⌋`, `N = n − 2m ≥ 3n/4`. -/
theorem qN_bound (n : ℕ) : 3 * n ≤ 4 * (n - 2 * (n / 8)) := by omega

end PaperSteps
end DyckCert
