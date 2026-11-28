/-
Levin–Peres–Wilmer, *Markov Chains and Mixing Times* (2nd ed.), Lemma 20.4, in the
quantitative form used by the mixing proof: `η_m ≤ 1/8` for all large `m`, where `η_m` is the
total-variation distance between `Binomial(4m, 1/2)` and `Poisson(m) + m`.

Proof route (see the submodules):
* `LPWEta.Reduce`   — `η_m = ∑_{k ≤ 4m} (P{Y=k} − P{Ψ+m=k})⁺`, and the ε-argument
  `etaSmall_of : BinVariance → CentralRatio → EtaSmall`;
* `LPWEta.Variance` — `BinVariance` (`Var Y = m`, Chebyshev input);
* `LPWEta.Central`  — Stirling: `P{Ψ = m} ≥ (39/40) P{Y = 2m}` for large `m`;
* `LPWEta.Ratio`    — telescoping consecutive ratios on each side of the centre;
* `LPWEta.Window`   — `CentralRatio`.
-/
import Dyckcert.UpperBound.LPWEta.Reduce
import Dyckcert.UpperBound.LPWEta.Variance
import Dyckcert.UpperBound.LPWEta.Window
namespace DyckCert
namespace LPW

/-- **LPW Lemma 20.4 (quantitative).** `∃ m₀, ∀ m ≥ m₀, η_m ≤ 1/8`. -/
theorem etaSmall : EtaSmall := etaSmall_of binVariance centralRatio

end LPW
end DyckCert
