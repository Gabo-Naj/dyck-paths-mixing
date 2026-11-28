/-
**Lemma `allcutbudget`**,
`A^- + A^+ ⪰ T` (`budgetBound`), from the matroid Poincaré inequality.

At each cut `k`, the product variance inequality (`cut_product`) splits
`E Var(f | H_k)` into a suffix-varying and a prefix-varying term.  The first is
bounded by the deletion fibres `U_{T,k}` (`prefix_bound`); the second is the
first one for `f ∘ rc` at the reversed cut `2n − k`.
-/
import Dyckcert.SpectralGap.AllCut.Matroid
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques Marginals

variable {n : ℕ}

lemma filter_rc (P : DyckWordN n → Prop) [DecidablePred P] :
    (univ.filter fun y => P (rcDyck n y)) = (univ.filter P).image (rcDyck n) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h; exact ⟨rcDyck n y, h, rcDyck_rcDyck n y⟩
  · rintro ⟨z, hz, rfl⟩; rwa [rcDyck_rcDyck]

/-- Conditioning on a key of the reverse complement. -/
lemma condAvg_comp_rc {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    condAvg n (fun y => key (rcDyck n y)) f x
      = condAvg n key (fun y => f (rcDyck n y)) (rcDyck n x) := by
  unfold condAvg avgOn
  rw [filter_rc (fun y => key y = key (rcDyck n x)),
    Finset.sum_image (fun a _ b _ h => (rcDyck_involutive n).injective h),
    Finset.card_image_of_injective _ (rcDyck_involutive n).injective]

/-- The prefix-varying term at cut `k` is the suffix-varying term of `f ∘ rc`
at cut `2n − k`. -/
lemma suffix_eq (k : ℕ) (f : DyckWordN n → ℝ) :
    ∑ x, (f x - condAvg n (sufKey n k) f x) ^ 2
      = ∑ x, ((fun y => f (rcDyck n y)) x
          - condAvg n (preKey n (2 * n - k)) (fun y => f (rcDyck n y)) x) ^ 2 := by
  set Q := condAvg n (preKey n (2 * n - k)) (fun y => f (rcDyck n y))
  have h : ∀ x, (f x - condAvg n (sufKey n k) f x) ^ 2
      = (fun z => (f (rcDyck n z) - Q z) ^ 2) (rcDyck n x) := by
    intro x
    have h1 : condAvg n (sufKey n k) f x = Q (rcDyck n x) :=
      condAvg_comp_rc (preKey n (2 * n - k)) f x
    simp only [h1, rcDyck_rcDyck]
  rw [Finset.sum_congr rfl fun x _ => h x]
  exact sum_rcDyck n (fun z => (f (rcDyck n z) - Q z) ^ 2)

/-- **Lemma `allcutbudget`**: `A^- + A^+ ⪰ T`. -/
theorem budgetBound (hMP : MatroidPoincare.Statement) : BudgetBound n := by
  intro f
  have hcut : ∀ k ∈ range (2 * n + 1),
      (∑ x, (f x - condAvg n (fun y : DyckWordN n => height n y.1 k) f x) ^ 2)
        ≤ (∑ T ∈ cores n, varSum (fibK n T k) f)
          + ∑ T ∈ cores n, varSum (fibK n T (2 * n + 1 - 1 - k))
              (fun y => f (rcDyck n y)) := by
    intro k hk
    have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h2 := prefix_bound hMP (2 * n - k) (fun y => f (rcDyck n y))
    rw [← suffix_eq] at h2
    rw [show 2 * n + 1 - 1 - k = 2 * n - k by omega]
    exact (cut_product k hk' f).trans (add_le_add (prefix_bound hMP k f) h2)
  have hsum := Finset.sum_le_sum hcut
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect
    (fun k => ∑ T ∈ cores n, varSum (fibK n T k) (fun y => f (rcDyck n y)))
    (2 * n + 1)] at hsum
  exact hsum

end AllCut
end DyckCert
