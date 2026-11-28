/-
Paper §`sec:mixing`, from the warm start to eq. `(cont)`, stated as in the paper:

* `WarmStart/Truncation`  — eq. `(K)` and eq. `(chi2)`, literal construction
  (`K = exp(1 + H(f)/η)`, `E = {f > K}`, `μ̃ = μ(·|Eᶜ)`, `χ² = E_π g² − 1`);
* `WarmStart/Contraction` — `χ²(μ S_t‖π) ≤ e^{−2λ_n t} χ²(μ‖π)` for any Poincaré
  constant, `λ_n = gap(L_n)/N_n`, and eq. `(lambdan)`;
* `WarmStart/ContMixing`  — eq. `(cont)`: `t^cont_mix(1/16) ≤ C n log(en)` from
  arbitrary point masses.
-/
import Dyckcert.UpperBound.WarmStart.Truncation
import Dyckcert.UpperBound.WarmStart.Contraction
import Dyckcert.UpperBound.WarmStart.ContMixing
