/-
The assembly of paper
"Proof of Theorem gapintro", conditional on three named inputs which are
discharged in the later parts:

* `BudgetBound n`      — Lemma `allcutbudget` (`A^- + A^+ ⪰ T`);
* `CloneRemainder n`   — Lemma `allcutclone`, deletion half
  (`E^- = 2L − A^- ⪰ (10/3) D_-` on `H_∅`);
* `DeletionPoincare n` — eq. `allcutDU`, deletion half (`D_- ⪰ Q`).

The addition halves are obtained from the deletion halves by the reverse
complement (`dirich_rc`, `varSum_univ_rc`, `cloneInvariant_rc`).
-/
import Dyckcert.SpectralGap.AllCut.Defs
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Marginals

/-- **Lemma `allcutbudget`** (fibre remainder), in the equivalent form
`A^- + A^+ ⪰ T`, i.e. `4 L_n ⪰ T + E^- + E^+` with `E^± = 2L_n − A^±`. -/
def BudgetBound (n : ℕ) : Prop :=
  ∀ f : DyckWordN n → ℝ, Tform n f ≤ Aminus n f + Aplus n f

/-- **Lemma `allcutclone`**, deletion half: on the clone-invariant sector,
`⟨f, E^- f⟩ ≥ (10/3) ⟨f, D_- f⟩`, with `E^- = 2 L_n − A^-`. -/
def CloneRemainder (n : ℕ) : Prop :=
  ∀ f : DyckWordN n → ℝ, CloneInvariant n f →
    10 / 3 * Dminus n f ≤ 2 * dirich n f - Aminus n f

/-- **Eq. `allcutDU`**, deletion half: `D_- ⪰ Q`, i.e. the variance is at most
the sum of the deletion-fibre variances (the matroid Poincaré inequality for
the Catalan matroid). -/
def DeletionPoincare (n : ℕ) : Prop :=
  ∀ f : DyckWordN n → ℝ, varSum univ f ≤ Dminus n f

/-- **The invariant-sector bound** `4⟨f, L f⟩ ≥ (4(n+1)/3 + 20/3) ‖f‖²`. -/
theorem invariant_bound_of {n : ℕ} (hF : AllCutFrame n) (hB : BudgetBound n)
    (hC : CloneRemainder n) (hD : DeletionPoincare n) (g : DyckWordN n → ℝ)
    (h0 : ∑ x, g x = 0) (hinv : CloneInvariant n g) :
    ((n : ℝ) + 6) / 3 * nrm2 n g ≤ dirich n g := by
  have hav : avgOn n univ g = 0 := by simp [avgOn, h0]
  have hvar : varSum univ g = nrm2 n g := by simp [varSum, h0, nrm2]
  have h1 := hF g
  simp only [hav, sub_zero] at h1
  have h2 := hB g
  have h3 := hC g hinv
  have h4 := hC _ (cloneInvariant_rc hinv)
  rw [dirich_rc] at h4
  have h5 := hD g
  have h6 := hD (fun x => g (rcDyck n x))
  rw [varSum_univ_rc] at h6
  unfold Aplus at h2
  rw [hvar] at h5 h6
  have hN : nrm2 n g = ∑ x, g x ^ 2 := rfl
  rw [← hN] at h1
  unfold Tform at h2
  linarith

end AllCut
end DyckCert
