/-
The matroid Poincaré (deletion) inequality `eq:deletion`, proved from scratch
(paper §`sec:matroid`, "The matroid step, from scratch").

Module map:
* `MatroidPoincare/Basic.lean`    — supports, stars, links; links keep exchange;
  the augmentation lemma behind parallel classes; diameter-2 connectivity.
* `MatroidPoincare/Rayleigh.lean` — abstract zero-threshold trickle-down for a
  weighted symmetric kernel (`P ≤ P²` + connectivity ⇒ `P ≤ 0` off constants),
  via a compact maximiser and a hand-made Lagrange argument (no spectral theorem).
* `MatroidPoincare/PairSums.lean` — pair sums, shift identities, the
  co-occurrence kernel and link identities.
* `MatroidPoincare/NegCorr.lean`  — negative correlation of two distinct elements
  of a uniform basis, in every rank (`nc_all`).
* `MatroidPoincare/Deletion.lean` — total variance, `Var(E[f|x]) ≤ Var(f)/r`,
  facets of links, and the induction on rank (`deletion`).
-/
import Dyckcert.SpectralGap.MatroidPoincare.Deletion
namespace DyckCert
namespace MatroidPoincare

/-- **Matroid Poincaré inequality** (paper eq. (deletion)), proved from scratch. -/
theorem matroidPoincare : Statement := by
  intro α _ ℬ r _ hr hex g
  exact deletion r ℬ hr hex g

end MatroidPoincare
end DyckCert
