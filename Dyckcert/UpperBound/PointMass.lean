/-
Paper §`sec:mixing` ("Continuous time: entropy decay") argued directly from a
point mass, as in the paper (no mixture trick):

* `Connectivity`   — the legal-transposition graph is connected
                     (`PointMass.adj_connected`, `PointMass.legalGraph_connected`);
* `Positivity`     — `f_t > 0` for every `t > 0`, from any initial probability
                     law (`PointMass.contDist_pos_of_prob`, `contDist_delta_pos`);
* `Entropy`        — eq. `dissipation` at every `t > 0`, continuity of
                     `t ↦ H(f_t)`, and the integrated form continued to `t = 0`;
* `InitialEntropy` — eq. `H0`: `H(δ_x/π) = log C_n ≤ n log 4`;
* `FirstHit`       — eq. `T1`: the first hitting time `T₁ ≤ 64 n log(en)`.
-/
import Dyckcert.UpperBound.PointMass.Connectivity
import Dyckcert.UpperBound.PointMass.Positivity
import Dyckcert.UpperBound.PointMass.Entropy
import Dyckcert.UpperBound.PointMass.InitialEntropy
import Dyckcert.UpperBound.PointMass.FirstHit
