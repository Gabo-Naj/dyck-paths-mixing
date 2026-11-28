/-
**the all-cut spectral-gap lower bound** (paper Theorem `gapintro`,
lower half, and the case `n = 2`; proof in Appendix A, §"The all-cut lower
bound").

Main results:
* `DyckCert.gap_lower_allcut` — `gap(L_n) ≥ (n+6)/3` for `n ≥ 3`, from
  `MatroidPoincare.Statement` (the matroid Poincaré inequality, eq. `deletion`)
  and `AllCutFrame` (Lemma `allcutframe`), both taken as hypotheses exactly as
  stated in `Dyckcert/SpectralGap/Statements.lean`;
* `DyckCert.gap_two`, `DyckCert.gap_two_sharp` — `gap(L_2) = 2`.

Module map (all under `Dyckcert/SpectralGap/AllCut/`):
* `VarAlg`   — finite variance algebra (Helmert/contrast decomposition, cut sums,
  rectangle identity);
* `Defs`     — the forms `D_±`, `A^±`, `T`, the fibres `U_T`, `U_{T,k}`, and the
  reverse-complement symmetry;
* `Assembly` — the final linear combination, conditional on three named inputs;
* `Prod`, `Cut` — the product variance inequality at one cut;
* `Matroid`  — eq. `allcutDU` (`deletionPoincare`) and the segment Poincaré bound;
* `Budget`   — Lemma `allcutbudget` (`budgetBound`);
* `Fibre`, `CloneAux`, `Clone`, `CloneSum` — eq. `allcutcontrasts` and Lemma
  `allcutclone` (`cloneRemainder`).
-/
import Dyckcert.SpectralGap.AllCut.Budget
import Dyckcert.SpectralGap.AllCut.CloneSum
import Dyckcert.SpectralGap.GapAssembly
namespace DyckCert

open Finset AllCut

/-- **Theorem `gapintro`, lower bound**: for `n ≥ 3`,
`gap(L_n) ≥ (n + 6)/3`, i.e. `((n+6)/3)‖f‖² ≤ ⟨f, L_n f⟩` for mean-zero `f`. -/
theorem gap_lower_allcut (hMP : MatroidPoincare.Statement)
    (hF : ∀ n, 2 ≤ n → AllCutFrame n) (n : ℕ) (hn : 3 ≤ n)
    (f : DyckWordN n → ℝ) (h0 : ∑ x, f x = 0) :
    ((n : ℝ) + 6) / 3 * nrm2 n f ≤ dirich n f := by
  have hR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine gap_of_invariant_sector (by omega) _ (by positivity) (by linarith)
    (fun g hg hginv => ?_) f h0
  exact invariant_bound_of (hF n (by omega)) (budgetBound hMP) (cloneRemainder (by omega))
    (deletionPoincare hMP) g hg (cloneInvariant_of_cloneSwap hginv)

/-- **`gap(L_2) ≥ 2`** (Theorem `gapintro`, case `n = 2`). -/
theorem gap_two (f : DyckWordN 2 → ℝ) (h0 : ∑ x, f x = 0) :
    2 * nrm2 2 f ≤ dirich 2 f :=
  gap_of_invariant_sector (by norm_num) 2 (by norm_num) (by norm_num)
    (fun g hg hginv => invariant_sector_two 2 g hg hginv) f h0

namespace GapTwo

/-- `UUDD`. -/
def wA : Fin (2 * 2) → Bool := ![true, true, false, false]
/-- `UDUD`. -/
def wB : Fin (2 * 2) → Bool := ![true, false, true, false]

lemma isDyck_wA : IsDyck 2 wA := by decide
lemma isDyck_wB : IsDyck 2 wB := by decide

lemma words_two : ∀ w : Fin (2 * 2) → Bool, IsDyck 2 w → w = wA ∨ w = wB := by decide

/-- The two Dyck words of semilength 2. -/
def a : DyckWordN 2 := ⟨wA, isDyck_wA⟩
/-- The two Dyck words of semilength 2. -/
def b : DyckWordN 2 := ⟨wB, isDyck_wB⟩

lemma a_ne_b : a ≠ b := by decide

lemma univ_two : (univ : Finset (DyckWordN 2)) = {a, b} := by
  ext x
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  rcases words_two x.1 x.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

lemma adj_ab : Adj 2 a b := by decide
lemma adj_ba : Adj 2 b a := by decide
lemma not_adj_self (x : DyckWordN 2) : ¬ Adj 2 x x := fun h => h.1 rfl

end GapTwo

/-- **`gap(L_2) = 2`**: the bound of `gap_two` is attained by the nonzero
mean-zero function `±1` on the single legal edge `UUDD — UDUD`. -/
theorem gap_two_sharp :
    ∃ f : DyckWordN 2 → ℝ, (∑ x, f x = 0) ∧ f ≠ 0 ∧ dirich 2 f = 2 * nrm2 2 f := by
  open GapTwo in
  refine ⟨fun x => if x = a then 1 else -1, ?_, ?_, ?_⟩
  · rw [univ_two, sum_pair a_ne_b]
    simp [a_ne_b.symm]
  · intro h
    have := congrFun h a
    simp at this
  · unfold dirich nrm2
    rw [univ_two, sum_pair a_ne_b, sum_pair a_ne_b, sum_pair a_ne_b, sum_pair a_ne_b]
    simp only [if_neg a_ne_b.symm, if_pos adj_ab, if_pos adj_ba,
      if_neg (not_adj_self a), if_neg (not_adj_self b)]
    norm_num

end DyckCert
