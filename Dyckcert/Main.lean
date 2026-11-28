import Dyckcert.Core
import Dyckcert.LowerBound.TVtoOne
import Dyckcert.UpperBound.AllEps
import Dyckcert.SpectralGap.ExactGapRemark
import Dyckcert.CompletionCliques.EntropyLemmas
import Dyckcert.UpperBound.MLSIClean
import Dyckcert.SpectralGap.GapTwelve.HeightCov
import Dyckcert.LowerBound.StatHeightExact
import Dyckcert.TowardsUpperBound.CorrExact
import Dyckcert.UpperBound.PointMass
import Dyckcert.UpperBound.WarmStart
import Dyckcert.SpectralGap.SectorDecomposition
import Dyckcert.SpectralGap.AllCutFrame.CorrExact
import Dyckcert.SpectralGap.AllCut.AdditionFibres
import Dyckcert.UpperBound.Steps
import Dyckcert.Setup.Laplacian
import Dyckcert.SpectralGap.Relaxation
import Dyckcert.SpectralGap.AllCut.ContrastsPerFibre
import Dyckcert.SpectralGap.QuotientBundle
import Dyckcert.SpectralGap.SectorBound
import Dyckcert.UpperBound.FromCGM
import Dyckcert.SpectralGap.FromDeletion
import Dyckcert.UpperBound.PointMass.CatalanOrder

/-!
# The main results of the paper, with their full statements

G. Najmias, P. Tetali, *The Mixing Time of the (lazy) Random Transposition Chain on Dyck
Paths*. Each theorem below restates a main result of the paper and is proved by the
development; Lean checks that each statement here is literally the proved one. Every other
labelled result of the paper is mapped to its Lean theorem in `INDEX.md`.

The only assumption is the Cryan–Guo–Mousa entropy contraction `OneSided.CGMContraction`,
an explicit hypothesis of the two upper bounds. Everything else uses only Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Notation:
* `DyckWordN n` is the set of Dyck words of semilength `n`.
* `dist n μ t` is the law after `t` steps of `P_n` from `μ`, and `tvDist` is total variation.
* `dirich n f = ⟨f, L_n f⟩` and `nrm2 n f = ∑ f²`, both unnormalised.
-/

namespace DyckCert
namespace Paper

open Finset ExactGapRemark

/-! ## Theorem 1.1 (main theorem) -/

/-- Theorem 1.1, upper bound: `t_mix(1/4) ≤ C·n·log(en)` for every `n ≥ 2`. -/
theorem thm_main_upper (hCGM : OneSided.CGMContraction) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ,
      C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ (t : ℝ) →
      ∀ x₀ : DyckWordN n, (tvDist n (dist n (delta n x₀) t) (pi' n) : ℝ) ≤ 1 / 4 :=
  mixing_upper_main hCGM

/-- Theorem 1.1, lower bound: for fixed `ε > 0`, `t_mix(1/4) > (1/2 − ε)·n·log n` for all
large `n`. -/
theorem thm_main_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x₀ : DyckWordN n, ∀ t : ℕ,
      (t : ℝ) ≤ (1 / 2 - ε) * n * Real.log n →
      (1 : ℚ) / 4 < tvDist n (dist n (delta n x₀) t) (pi' n) :=
  mixing_lower ε hε

/-- Theorem 1.1, "consequently": for every fixed `ε' ∈ (0,1)`,
`t_mix(ε') ≤ C_{ε'}·n·log(en)` … -/
theorem thm_main_upper_all_eps (hCGM : OneSided.CGMContraction) (ε' : ℝ) (hε : 0 < ε') :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ,
      C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ (t : ℝ) →
      ∀ x₀ : DyckWordN n, (tvDist n (dist n (delta n x₀) t) (pi' n) : ℝ) ≤ ε' :=
  mixing_upper_all_eps hCGM ε' hε

/-- … and `t_mix(ε') > (1/2 − ε)·n·log n` for all large `n`. -/
theorem thm_main_lower_all_eps (ε' : ℝ) (h0 : 0 < ε') (h1 : ε' < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x₀ : DyckWordN n, ∀ t : ℕ,
      (t : ℝ) ≤ (1 / 2 - ε) * n * Real.log n →
      (ε' : ℝ) < tvDist n (dist n (delta n x₀) t) (pi' n) :=
  mixing_lower_all_eps ε' h0 h1 ε hε

/-- The uniform measure is stationary for `P_n`. -/
theorem stationary (n : ℕ) (hn : 1 ≤ n) : stepDist n (pi' n) = pi' n :=
  stepDist_pi n hn

/-! ## Proposition `prop:lower` -/

/-- Started from `UⁿDⁿ`, at time `⌊(1/2 − ε) n log n⌋` the total-variation distance to
stationarity tends to `1`. -/
theorem prop_lower (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Filter.Tendsto (fun n : ℕ => ((tvDist n (dist n (delta n (mountainWord n))
        ⌊(1 / 2 - ε) * n * Real.log n⌋₊) (pi' n) : ℚ) : ℝ)) Filter.atTop (nhds 1) :=
  mixing_lower_tv_one ε hε hε2

/-! ## Theorem `thm:gapintro` (spectral gap) -/

/-- For `n ≥ 3`, `(n+6)/3 ≤ gap(L_n) ≤ n`; and `gap(L_2) = 2`. -/
theorem thm_gap :
    (∀ n : ℕ, 3 ≤ n → ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
        ((n : ℝ) + 6) / 3 * nrm2 n f ≤ dirich n f) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ f : DyckWordN n → ℝ, (∑ x, f x = 0) ∧ (∃ x, f x ≠ 0) ∧
        dirich n f ≤ (n : ℝ) * nrm2 n f) ∧
    (∀ f : DyckWordN 2 → ℝ, ∑ x, f x = 0 → 2 * nrm2 2 f ≤ dirich 2 f) ∧
    (∃ f : DyckWordN 2 → ℝ, (∑ x, f x = 0) ∧ f ≠ 0 ∧ dirich 2 f = 2 * nrm2 2 f) :=
  spectral_gap_theorem

/-- In particular `gap(L_n) ≥ n/3` for every `n ≥ 2`. -/
theorem thm_gap_n3 (n : ℕ) (hn : 2 ≤ n) (f : DyckWordN n → ℝ) (h0 : ∑ x, f x = 0) :
    (n : ℝ) / 3 * nrm2 n f ≤ dirich n f :=
  gap_lower_n3 n hn f h0

/-- Hence the relaxation time of `P_n` is of order exactly `n`: `t_rel = 1/λ_n` (the inverse
absolute spectral gap of `P_n`) satisfies `2n − 1 ≤ t_rel ≤ 3(2n − 1)` for every `n ≥ 2`. -/
theorem thm_gap_relaxation (n : ℕ) (hn : 2 ≤ n) :
    Relaxation.tRel n = 1 / WarmStart.lambdaN n ∧
      2 * (n : ℝ) - 1 ≤ Relaxation.tRel n ∧ Relaxation.tRel n ≤ 3 * (2 * (n : ℝ) - 1) ∧
      (n : ℝ) ≤ Relaxation.tRel n ∧ Relaxation.tRel n ≤ 6 * n :=
  Relaxation.relaxation_time_order_n n hn

/-- Appendix A, the simpler theorem: `gap(L_n) ≥ n/12` for every `n ≥ 2`. -/
theorem thm_gap_n12 (n : ℕ) (hn : 2 ≤ n) (f : DyckWordN n → ℝ) (h0 : ∑ x, f x = 0) :
    (n : ℝ) / 12 * nrm2 n f ≤ dirich n f :=
  gap_lower_n12 n hn f h0

/-- Proposition `prop:gapupper`: `L_n ψ = n ψ` for the clone-block test function `ψ`. -/
theorem prop_gapupper (n : ℕ) (hn : 2 ≤ n) (x : DyckWordN n) :
    (∑ y, if Adj n x y then tf hn x - tf hn y else 0) = (n : ℝ) * tf hn x :=
  gapUpper_eigen n hn x

/-! ## Concluding remark (2): the exact gap -/

/-- `gap(L_n) = min{n, gap(N_{0,n−1})}`, in Rayleigh form: `gap(L_n) ≥ c` iff
`c ≤ n` and `gap(N_{0,n−1}) ≥ c`. (At `n = 2` the Motzkin space is a single point, and the
condition on it holds vacuously.) -/
theorem remark_gap_identity (n : ℕ) (hn : 2 ≤ n) (c : ℝ) :
    DyckPoincare n c ↔ (c ≤ n ∧ MotzkinPoincare (n - 1) c) :=
  dyckPoincare_iff n hn c

/-- The conjecture `gap(L_n) = n` for all `n ≥ 2` is equivalent to
`gap(N_{0,m}) ≥ m+1` for all `m`. -/
theorem remark_conjecture_iff :
    (∀ n : ℕ, 2 ≤ n → DyckGapEq n n) ↔ (∀ m : ℕ, MotzkinPoincare m ((m : ℝ) + 1)) :=
  conjecture_iff_all

/-- … and it follows from `Q_{0,m} ⪰ ((m+1)/4)(I − Π_const)` via the heat-bath
comparison. -/
theorem remark_heatbath (m : ℕ) (h : HeatBathVariance m) :
    MotzkinPoincare m ((m : ℝ) + 1) :=
  motzkinPoincare_of_heatBath m h

end Paper
end DyckCert
