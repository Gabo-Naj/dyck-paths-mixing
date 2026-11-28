/-
The simpler linear spectral gap `gap(L_n) ≥ n/12` for every `n ≥ 2`
(paper Appendix A, §"A simpler linear spectral gap for Dyck transpositions").

The only input is the matroid deletion inequality `MatroidPoincare.Statement`
(paper eq. (deletion)), proved in another module.

Module map:
* `GapTwelve/Var`       — conditional averages, spreads, the clique energy formula;
* `GapTwelve/Assembly`  — step (3), conditional on the three named inputs;
* `GapTwelve/Reveal`    — step (1), eq. (ends), from `MatroidPoincare.Statement`;
* `GapTwelve/Splice`    — the Markov property of heights (cut-and-paste);
* `GapTwelve/Kernel`, `Ballot` — the height kernels and the up-step probability;
* `GapTwelve/Lipschitz`, `Contract` — Lipschitz contraction by `a/b`;
* `GapTwelve/Power`, `Ends` — from Lipschitz decay to `‖K‖ ≤ a/b` on centred functions;
* `GapTwelve/TwoEnds`   — step (2), the correlation bound `|E[uv]| ≤ (1/3)‖u‖‖v‖`.
-/
import Dyckcert.SpectralGap.GapTwelve.Reveal
import Dyckcert.SpectralGap.GapTwelve.TwoEnds
namespace DyckCert

open GapTwelve

/-- **`gap(L_n) ≥ n/12` for every `n ≥ 2`** (paper Appendix A, Theorem of
§"A simpler linear spectral gap"), unnormalised: for centred `f`,
`(n/12) ∑ f² ≤ ∑_{x,y adjacent} (f x − f y)²/2`. -/
theorem gap_lower_twelve (hMP : MatroidPoincare.Statement) (n : ℕ) (hn : 2 ≤ n)
    (f : DyckWordN n → ℝ) (h0 : ∑ x, f x = 0) :
    (n : ℝ) / 12 * nrm2 n f ≤ dirich n f := by
  have hC : EndsCorrelation n (n / 4) := by
    rcases Nat.eq_zero_or_pos (n / 4) with h | h
    · rw [h]; exact endsCorrelation_zero
    · exact endsCorrelation (n / 4) h (by omega)
  exact gap_of_parts n (n / 4) (by omega)
    (revealLeft hMP (by omega) (n / 4) (by omega))
    (revealRight hMP (by omega) (n / 4) (by omega)) hC f h0

end DyckCert
