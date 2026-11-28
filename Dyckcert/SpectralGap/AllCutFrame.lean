/-
**The all-cut variance bound** (paper Lemma `lem:allcutframe`, Appendix A,
§"The all-cut lower bound"): for every `n ≥ 2` and every `f : DyckWordN n → ℝ`,
`(4(n+1)/3) ∑ (f − mean f)² ≤ ∑_{k=0}^{2n} ∑ (f − E[f | H_k])²`.

Module map (all in `Dyckcert/SpectralGap/AllCutFrame/`):
* `Basic`   — the conditional-average toolkit (projection identities).
* `Splice`  — the Markov property of the height chain (suffix-exchange involution).
* `Chen`    — an abstract nearest-neighbour spectral bound (Chen/Hardy argument),
              used for the one-step bound in place of the paper's
              Lipschitz-seminorm argument; only the degree-one eigenfunction
              `z = h(h+2)` is needed.
* `Ballot`  — the one-step transition law from the ballot numbers, in the form
              `E[z(H_{k+1}) | H_k] = (1 − 2/(ℓ−k)) z(H_k) + 3`.
* `OneStep` — the reversed identity (via reverse–complement) and the one-step bound
              `‖E[u | H_k]‖² ≤ ((ℓ−k−2)/(ℓ−k))((k−1)/(k+1)) ‖u‖²`.
* `Chain`   — the correlation bound `ρ_{kl}²` (paper eq. `eq:allcutcorr`, upper bound).
* `Schur`   — the Schur test with `v_k = √(k(k−1)(ℓ−k)(ℓ−k−1))` and the assembly.
-/
import Dyckcert.SpectralGap.AllCutFrame.Chain
namespace DyckCert

/-- **All-cut variance bound** (paper Lemma `lem:allcutframe`). -/
theorem allCutFrame (n : ℕ) (hn : 2 ≤ n) : AllCutFrame n :=
  ACF.allCutFrame_of_corr n hn (ACF.corrBound n)

end DyckCert
