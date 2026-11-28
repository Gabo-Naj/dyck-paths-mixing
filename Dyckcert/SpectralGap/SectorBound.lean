import Dyckcert.SpectralGap.SectorDecomposition
import Dyckcert.SpectralGap.OddSector

/-!
# Lemma `lem:sectors` in sector form

For every nonempty `J`, each `f ∈ H_J` satisfies `⟨f, L_n f⟩ ≥ n ‖f‖²`.
It is `oddSector_bound` applied to any one block `j ∈ J`: a function in `H_J` is odd
under the clone involution `τ_j`.
-/

namespace DyckCert
namespace SectorDec

open Finset

/-- **Lemma `lem:sectors`.** If `J ≠ ∅` and `f ∈ H_J`, then `n · ∑ f² ≤ ⟨f, L_n f⟩`
(unnormalised forms). -/
theorem lem_sectors {n : ℕ} (J : Finset (Fin (n - 1))) (hJ : J.Nonempty)
    (f : DyckWordN n → ℝ) (hf : InSector J f) :
    (n : ℝ) * ∑ x, f x ^ 2 ≤
      ∑ x, ∑ y, if Adj n x y then (f x - f y) ^ 2 / 2 else 0 := by
  obtain ⟨j, hj⟩ := hJ
  have hn : 2 ≤ n := by have := j.isLt; omega
  refine oddSector_bound n hn (blk n j) f ?_
  intro x h
  have hx := hf j x
  simp only [sgn, hj, if_true] at hx
  have : (⟨cloneSwap n (blk n j) x.1, h⟩ : DyckWordN n) = tau n j x := rfl
  rw [this, hx]; ring

end SectorDec
end DyckCert
