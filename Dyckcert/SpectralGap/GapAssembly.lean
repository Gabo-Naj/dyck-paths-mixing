/-
Elementary facts about the Dirichlet form `dirich` of `L_n` used by the
spectral-gap and mixing assemblies (paper Appendix `app:gap`):

* `dirich_eq_inline` — `dirich` with the adjacency predicate spelled out, the
  form in which gap hypotheses are stated in
  `SectionTwelveAssembly.mixing_upper_of_gap` and `SectionTwelve.chiSq_contraction`;
* `dirich_nonneg` — the Dirichlet form is nonnegative;
* `invariant_sector_two` — for `n = 2` the clone-invariant sector carries no
  nonzero mean-zero function, so every constant is a Poincaré constant there
  (used for `gap_two` in `Dyckcert/SpectralGap/AllCut.lean`).
-/
import Dyckcert.SpectralGap.Quotient
import Dyckcert.SpectralGap.Sectors
namespace DyckCert

open Finset

/-! ## Bridging the two spellings of the Dirichlet form -/

/-- `dirich n f` with the adjacency predicate `Adj` spelled out inline. -/
theorem dirich_eq_inline (n : ℕ) (f : DyckWordN n → ℝ) :
    dirich n f =
      ∑ x, ∑ y, if (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) then
        (f x - f y) ^ 2 / 2 else 0 := rfl

/-- The Dirichlet form is a sum of nonnegative terms. -/
theorem dirich_nonneg (n : ℕ) (f : DyckWordN n → ℝ) : 0 ≤ dirich n f := by
  unfold dirich
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split
  · positivity
  · exact le_rfl

/-! ## The invariant sector for `n = 2` -/

/-- **The `n = 2` invariant sector.**  For `n = 2` the clone-invariant quotient
is a single Motzkin state, so a clone-invariant mean-zero function vanishes
identically and *every* constant `c` is admissible on the invariant sector. -/
theorem invariant_sector_two (c : ℝ) (g : DyckWordN 2 → ℝ) (h0 : (∑ x, g x) = 0)
    (hinv : ∀ j : Fin 2, ∀ x : DyckWordN 2, ∀ h : IsDyck 2 (cloneSwap 2 j x.1),
      g ⟨cloneSwap 2 j x.1, h⟩ = g x) :
    c * nrm2 2 g ≤ dirich 2 g := by
  have hz := cloneInv_meanZero_eq_zero_two g (cloneInv_of_cloneSwap hinv) h0
  have hn0 : nrm2 2 g = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hz x]; ring
  rw [hn0, mul_zero]
  exact dirich_nonneg 2 g

end DyckCert
