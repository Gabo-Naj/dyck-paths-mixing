/-
Shared definitions for the Levin–Peres(–Wilmer) comparison, *Markov Chains and Mixing
Times*, 2nd ed. (AMS 2017), §20.2.

Theorem 20.3(ii) (book, verbatim in substance): Let `P` be an irreducible transition
matrix, not necessarily aperiodic or reversible, `P̃ = (I + P)/2` its lazy version and
`H_t` the heat kernel of `P` run at rate 1.  Let `Y ~ Binomial(4m, 1/2)`,
`Ψ ~ Poisson(m)` and `η_m := ‖P{Y ∈ ·} − P{Ψ + m ∈ ·}‖_TV`.  Then
`‖P̃^{4m}(x,·) − π‖_TV ≤ ‖H_m(x,·) − π‖_TV + η_m`.

Lemma 20.4: `η_m → 0` as `m → ∞`.

`eta m` below is `η_m`, written with finite sums.  `Y` lives on `{0, …, 4m}`, so
`‖Y − (Ψ+m)‖_TV = ½ (∑_{k ≤ 4m} |P{Y=k} − P{Ψ+m=k}| + P{Ψ + m > 4m})`, and
`P{Ψ + m > 4m} = 1 − ∑_{k ≤ 4m} P{Ψ+m=k}`.
-/
import Mathlib

namespace DyckCert
namespace LPW

open Finset

/-- `P{Binomial(N, 1/2) = k}`. -/
noncomputable def binHalf (N k : ℕ) : ℝ := (N.choose k : ℝ) / 2 ^ N

/-- `P{Poisson(λ) = k}`. -/
noncomputable def poi (lam : ℝ) (k : ℕ) : ℝ := Real.exp (-lam) * lam ^ k / k.factorial

/-- `P{Poisson(m) + m = k}`. -/
noncomputable def poiShift (m k : ℕ) : ℝ := if m ≤ k then poi m (k - m) else 0

/-- `η_m = ‖Binomial(4m, 1/2) − (Poisson(m) + m)‖_TV` (LPW Theorem 20.3(ii)). -/
noncomputable def eta (m : ℕ) : ℝ :=
  (1 / 2) * ((∑ k ∈ range (4 * m + 1), |binHalf (4 * m) k - poiShift m k|)
    + (1 - ∑ k ∈ range (4 * m + 1), poiShift m k))

/-- The quantitative form of LPW Lemma 20.4 that the mixing proof needs. -/
def EtaSmall : Prop := ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → eta m ≤ 1 / 8

end LPW
end DyckCert
