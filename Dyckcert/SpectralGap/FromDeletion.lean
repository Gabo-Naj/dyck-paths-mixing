import Dyckcert.SpectralGap.AllCut.AdditionFibres
import Dyckcert.SpectralGap.GapTwelve.Reveal
import Dyckcert.SpectralGap.MatroidPoincare

/-!
# Appendix A results with the deletion inequality discharged

Some Appendix A theorems take the matroid deletion inequality `MatroidPoincare.Statement`
(`eq:deletion`) as an argument. It is proved as `MatroidPoincare.matroidPoincare`, and the
theorems below state the results without it, as in the paper.
-/

namespace DyckCert

open Finset MatroidPoincare

namespace GapTwelve

/-- `eq:ends`, each end separately and for every `m ≤ n`:
`(m+1)·E Var(f | X) ≤ 𝓔(f)` and `(m+1)·E Var(f | Y) ≤ 𝓔(f)` (unnormalised). -/
theorem reveal_ends {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ n) (f : DyckWordN n → ℝ) :
    ((m : ℝ) + 1) * ∑ x, (f x - condAvg n (prefixKey n m) f x) ^ 2 ≤ dirich n f ∧
    ((m : ℝ) + 1) * ∑ x, (f x - condAvg n (suffixKey n m) f x) ^ 2 ≤ dirich n f :=
  ⟨revealLeft matroidPoincare hn m hm f, revealRight matroidPoincare hn m hm f⟩

end GapTwelve

namespace AllCut

/-- `eq:allcutDU`: `D_- ⪰ Q` and `D_+ ⪰ Q` (unnormalised). -/
theorem allcutDU {n : ℕ} (f : DyckWordN n → ℝ) :
    varSum univ f ≤ Dminus n f ∧ varSum univ f ≤ DplusPaper n f :=
  allcutDU_paper matroidPoincare f

/-- Lemma `lem:allcutbudget`: `4 L_n ⪰ T + E^- + E^+` (unnormalised). -/
theorem allcutbudget {n : ℕ} (f : DyckWordN n → ℝ) :
    Tform n f + EminusForm n f + EplusPaper n f ≤ 4 * dirich n f :=
  allcutbudget_paper matroidPoincare f

end AllCut
end DyckCert
