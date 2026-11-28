/-
**the explicit addition-fibre forms**
of paper §"The completion-fibre comparison".

`Defs.lean` *defines* `D_+ f := D_-(f ∘ rc)` and `A^+ f := A^-(f ∘ rc)`.  Here
we define the paper's explicit forms, viewing paths as up-sets:

* `addCores n`        : all `(n+1)`-sets `S` of positions;
* `addFibre n S`      : `V_S = {S − a ∈ D_n}` (literally: `upSet x = S.erase a`
  for some `a ∈ S`);
* `addFibreK n S k`   : `V_{S,k} = {S − a ∈ D_n : a ≤ k}`; positions are
  `0`-indexed here, so the paper's `a ≤ k` reads `a + 1 ≤ k`;
* `DplusPaper n f = ∑_S V_{V_S}(f)`, `AplusPaper n f = ∑_{k=0}^{2n} ∑_S V_{V_{S,k}}(f)`
  (unnormalised by `C_n`, like `Dminus`, `Aminus`).

We prove `DplusPaper = Dplus` and `AplusPaper = Aplus` (`DplusPaper_eq`,
`AplusPaper_eq`): the reverse complement maps `V_S` onto the deletion fibre
`U_{T}` with `T = rcSet S = {i : rev i ∉ S}`, and `V_{S,k}` onto `U_{T,2n−k}`.
-/
import Dyckcert.SpectralGap.AllCut.Budget
import Dyckcert.SpectralGap.AllCut.CloneSum
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques Marginals

variable (n : ℕ)

/-- The addition cores: all `(n+1)`-sets of positions. -/
def addCores : Finset (Finset (Fin (2 * n))) :=
  (univ : Finset (Fin (2 * n))).powersetCard (n + 1)

/-- The addition fibre `V_S = {S − a ∈ D_n}`. -/
def addFibre (S : Finset (Fin (2 * n))) : Finset (DyckWordN n) :=
  univ.filter fun x => ∃ a ∈ S, upSet n x = S.erase a

/-- The cut-restricted addition fibre `V_{S,k} = {S − a ∈ D_n : a ≤ k}`
(paper positions are `1`-indexed: the `0`-indexed position `a` is the paper's
`a + 1`). -/
def addFibreK (S : Finset (Fin (2 * n))) (k : ℕ) : Finset (DyckWordN n) :=
  univ.filter fun x => ∃ a ∈ S, upSet n x = S.erase a ∧ (a : ℕ) + 1 ≤ k

/-- `C_n ⟨f, D_+ f⟩ = ∑_{|S| = n+1} V_{V_S}(f)`, the paper's explicit form. -/
noncomputable def DplusPaper (f : DyckWordN n → ℝ) : ℝ :=
  ∑ S ∈ addCores n, varSum (addFibre n S) f

/-- `C_n ⟨f, A^+ f⟩ = ∑_{k=0}^{2n} ∑_{|S| = n+1} V_{V_{S,k}}(f)`, the paper's
explicit form. -/
noncomputable def AplusPaper (f : DyckWordN n → ℝ) : ℝ :=
  ∑ k ∈ range (2 * n + 1), ∑ S ∈ addCores n, varSum (addFibreK n S k) f

/-- The reverse–complement of a set of positions: `{i : rev i ∉ A}`. -/
def rcSet (A : Finset (Fin (2 * n))) : Finset (Fin (2 * n)) :=
  univ.filter fun i => Fin.rev i ∉ A

variable {n}

@[simp] lemma mem_rcSet (A : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    i ∈ rcSet n A ↔ Fin.rev i ∉ A := by simp [rcSet]

lemma rcSet_rcSet (A : Finset (Fin (2 * n))) : rcSet n (rcSet n A) = A := by
  ext i; simp

lemma rcSet_eq_compl (A : Finset (Fin (2 * n))) : rcSet n A = (A.image Fin.rev)ᶜ := by
  ext i
  simp only [mem_rcSet, mem_compl, mem_image, not_exists, not_and]
  constructor
  · intro h j hj hji; subst hji; rw [Fin.rev_rev] at h; exact h hj
  · intro h hi; exact h _ hi (Fin.rev_rev i)

lemma card_rcSet (A : Finset (Fin (2 * n))) : (rcSet n A).card = 2 * n - A.card := by
  rw [rcSet_eq_compl, card_compl, Fintype.card_fin,
    card_image_of_injective _ Fin.rev_injective]

lemma rcSet_erase (S : Finset (Fin (2 * n))) (a : Fin (2 * n)) :
    rcSet n (S.erase a) = insert (Fin.rev a) (rcSet n S) := by
  ext i
  simp only [mem_rcSet, mem_erase, mem_insert, not_and_or, not_not, ne_eq]
  rw [Fin.rev_eq_iff]

lemma upSet_rcDyck (x : DyckWordN n) : upSet n (rcDyck n x) = rcSet n (upSet n x) := by
  ext i
  simp [rcDyck, rcWord]

/-- `upSet (rc y) = S − a` iff `upSet y = rcSet S + rev a`. -/
lemma upSet_rc_eq_erase_iff (y : DyckWordN n) (S : Finset (Fin (2 * n))) (a : Fin (2 * n)) :
    upSet n (rcDyck n y) = S.erase a ↔ upSet n y = insert (Fin.rev a) (rcSet n S) := by
  rw [upSet_rcDyck, ← rcSet_erase]
  constructor
  · intro h; rw [← h, rcSet_rcSet]
  · intro h; rw [h, rcSet_rcSet]

lemma mem_image_rcDyck (A : Finset (DyckWordN n)) (y : DyckWordN n) :
    y ∈ A.image (rcDyck n) ↔ rcDyck n y ∈ A := by
  simp only [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; rwa [rcDyck_rcDyck]
  · intro h; exact ⟨_, h, rcDyck_rcDyck n y⟩

/-- Members of a deletion fibre `U_T` (`|T| = n − 1`) are exactly the `T + a`. -/
lemma mem_clique_iff_insert {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    (x : DyckWordN n) : x ∈ clique n T ↔ ∃ a ∉ T, upSet n x = insert a T := by
  rw [mem_clique]
  constructor
  · intro h
    obtain ⟨a, ha, h'⟩ := Finset.exists_eq_insert_iff.mpr ⟨h, by rw [hT, card_upSet]; omega⟩
    exact ⟨a, ha, h'.symm⟩
  · rintro ⟨a, -, h⟩; rw [h]; exact subset_insert _ _

/-- The cut-restricted deletion fibre `U_{T,k}` is, literally, `{T + a : a > k}`
(paper `1`-indexed; `k ≤ a` with `0`-indexed `a`). -/
lemma mem_fibK_iff_insert {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    (k : ℕ) (x : DyckWordN n) :
    x ∈ fibK n T k ↔ ∃ a ∉ T, upSet n x = insert a T ∧ k ≤ (a : ℕ) := by
  unfold fibK
  rw [mem_filter, mem_clique_iff_insert hT hn]
  constructor
  · rintro ⟨⟨a, ha, h⟩, hk⟩
    rw [addPos_of_insert ha h] at hk
    exact ⟨a, ha, h, hk⟩
  · rintro ⟨a, ha, h, hk⟩
    exact ⟨⟨a, ha, h⟩, by rw [addPos_of_insert ha h]; exact hk⟩

lemma one_le_of_card_eq {S : Finset (Fin (2 * n))} (hS : S.card = n + 1) : 1 ≤ n := by
  have := S.card_le_univ
  rw [Fintype.card_fin] at this
  omega

lemma card_rcSet_of_card {S : Finset (Fin (2 * n))} (hS : S.card = n + 1) :
    (rcSet n S).card = n - 1 := by
  rw [card_rcSet, hS]; omega

/-- **The reverse complement maps `V_S` onto `U_T`, `T = rcSet S`.** -/
lemma image_rc_addFibre {S : Finset (Fin (2 * n))} (hS : S.card = n + 1) :
    (addFibre n S).image (rcDyck n) = clique n (rcSet n S) := by
  ext y
  rw [mem_image_rcDyck, mem_clique_iff_insert (card_rcSet_of_card hS) (one_le_of_card_eq hS)]
  simp only [addFibre, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨Fin.rev a, by simpa using ha, (upSet_rc_eq_erase_iff y S a).1 h⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨Fin.rev b, by simpa using hb, (upSet_rc_eq_erase_iff y S _).2 ?_⟩
    rw [Fin.rev_rev]; exact h

/-- **The reverse complement maps `V_{S,k}` onto `U_{T,2n−k}`, `T = rcSet S`.** -/
lemma image_rc_addFibreK {S : Finset (Fin (2 * n))} (hS : S.card = n + 1) (k : ℕ) :
    (addFibreK n S k).image (rcDyck n) = fibK n (rcSet n S) (2 * n - k) := by
  ext y
  rw [mem_image_rcDyck, mem_fibK_iff_insert (card_rcSet_of_card hS) (one_le_of_card_eq hS)]
  simp only [addFibreK, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, h, hk⟩
    refine ⟨Fin.rev a, by simpa using ha, (upSet_rc_eq_erase_iff y S a).1 h, ?_⟩
    have := a.isLt
    rw [Fin.val_rev]; omega
  · rintro ⟨b, hb, h, hk⟩
    refine ⟨Fin.rev b, by simpa using hb, (upSet_rc_eq_erase_iff y S _).2 ?_, ?_⟩
    · rw [Fin.rev_rev]; exact h
    · have := b.isLt
      rw [Fin.val_rev]; omega

/-! ## The identification `D_+ = DplusPaper`, `A^+ = AplusPaper` -/

lemma varSum_addFibre {S : Finset (Fin (2 * n))} (hS : S.card = n + 1)
    (f : DyckWordN n → ℝ) :
    varSum (addFibre n S) f = varSum (clique n (rcSet n S)) (fun x => f (rcDyck n x)) := by
  rw [← image_rc_addFibre hS,
    AllCut.varSum_image _ _ (rcDyck_bijective n).1.injOn]
  congr 1
  funext x
  simp [rcDyck_rcDyck]

lemma varSum_addFibreK {S : Finset (Fin (2 * n))} (hS : S.card = n + 1) (k : ℕ)
    (f : DyckWordN n → ℝ) :
    varSum (addFibreK n S k) f
      = varSum (fibK n (rcSet n S) (2 * n - k)) (fun x => f (rcDyck n x)) := by
  rw [← image_rc_addFibreK hS,
    AllCut.varSum_image _ _ (rcDyck_bijective n).1.injOn]
  congr 1
  funext x
  simp [rcDyck_rcDyck]

/-- `S ↦ rcSet S` is a bijection from the `(n+1)`-sets onto the `(n−1)`-sets. -/
lemma sum_addCores_rcSet (hn : 1 ≤ n) (g : Finset (Fin (2 * n)) → ℝ) :
    ∑ S ∈ addCores n, g (rcSet n S) = ∑ T ∈ cores n, g T := by
  refine Finset.sum_nbij' (rcSet n) (rcSet n) ?_ ?_ (fun S _ => rcSet_rcSet S)
    (fun T _ => rcSet_rcSet T) (fun _ _ => rfl)
  · intro S hS
    simp only [addCores, mem_powersetCard, subset_univ, true_and] at hS
    simp only [cores, mem_powersetCard, subset_univ, true_and, card_rcSet, hS]
    omega
  · intro T hT
    simp only [cores, mem_powersetCard, subset_univ, true_and] at hT
    simp only [addCores, mem_powersetCard, subset_univ, true_and, card_rcSet, hT]
    omega

lemma dyck_zero_eq (x y : DyckWordN 0) : x = y :=
  Subtype.ext (funext fun i => absurd i.isLt (by omega))

lemma varSum_zero (C : Finset (DyckWordN 0)) (g : DyckWordN 0 → ℝ) : varSum C g = 0 :=
  varSum_of_card_le_one C (Finset.card_le_one.mpr fun a _ b _ => dyck_zero_eq a b) g

lemma addCores_zero : addCores 0 = ∅ := by
  simp [addCores]

/-- **`D_+` in the paper's explicit form**: `∑_S V_{V_S}(f) = D_+ f`. -/
theorem DplusPaper_eq (f : DyckWordN n → ℝ) : DplusPaper n f = Dplus n f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [DplusPaper, Dplus, Dminus, addCores_zero, varSum_zero]
  unfold DplusPaper Dplus Dminus
  rw [← sum_addCores_rcSet hn]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [addCores, mem_powersetCard, subset_univ, true_and] at hS
  exact varSum_addFibre hS f

/-- **`A^+` in the paper's explicit form**: `∑_{k=0}^{2n} ∑_S V_{V_{S,k}}(f) = A^+ f`. -/
theorem AplusPaper_eq (f : DyckWordN n → ℝ) : AplusPaper n f = Aplus n f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [AplusPaper, Aplus, Aminus, addCores_zero, varSum_zero]
  unfold AplusPaper Aplus Aminus
  rw [← Finset.sum_range_reflect _ (2 * n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← sum_addCores_rcSet hn]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [addCores, mem_powersetCard, subset_univ, true_and] at hS
  rw [varSum_addFibreK hS _ f]
  have hk' := mem_range.mp hk
  congr 2
  omega

/-! ## The paper's statements for the explicit forms -/

variable (n) in
/-- `C_n ⟨f, E^- f⟩` with `E^- = 2 L_n − A^-`. -/
noncomputable def EminusForm (f : DyckWordN n → ℝ) : ℝ := 2 * dirich n f - Aminus n f

variable (n) in
/-- `C_n ⟨f, E^+ f⟩` with `E^+ = 2 L_n − A^+`, `A^+` in the paper's explicit form. -/
noncomputable def EplusPaper (f : DyckWordN n → ℝ) : ℝ := 2 * dirich n f - AplusPaper n f

/-- **Eq. `allcutDU`**: `D_- ⪰ Q` and `D_+ ⪰ Q`, with `D_+` the explicit
addition-fibre form `∑_S V_{V_S}`, given the matroid Poincaré inequality. -/
theorem allcutDU_paper (hMP : MatroidPoincare.Statement) (f : DyckWordN n → ℝ) :
    varSum univ f ≤ Dminus n f ∧ varSum univ f ≤ DplusPaper n f := by
  refine ⟨deletionPoincare hMP f, ?_⟩
  rw [DplusPaper_eq]
  have h := deletionPoincare (n := n) hMP (fun x => f (rcDyck n x))
  rwa [varSum_univ_rc] at h

/-- **Lemma `allcutbudget`**: `4 L_n ⪰ T + E^- + E^+`, with `E^+ = 2 L_n − A^+`
and `A^+` the explicit form `∑_k ∑_S V_{V_{S,k}}`. -/
theorem allcutbudget_paper (hMP : MatroidPoincare.Statement) (f : DyckWordN n → ℝ) :
    Tform n f + EminusForm n f + EplusPaper n f ≤ 4 * dirich n f := by
  have h := budgetBound (n := n) hMP f
  rw [← AplusPaper_eq] at h
  unfold EminusForm EplusPaper
  linarith

lemma dirich_zero (f : DyckWordN 0 → ℝ) : dirich 0 f = 0 := by
  unfold dirich
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  rw [dyck_zero_eq x y]
  simp

/-- **Lemma `allcutclone`** (both halves, every `n`): on the clone-invariant
sector, `⟨f, E^- f⟩ ≥ (10/3)⟨f, D_- f⟩` and `⟨f, E^+ f⟩ ≥ (10/3)⟨f, D_+ f⟩`,
with `D_+`, `E^+` in the paper's explicit addition-fibre form. -/
theorem allcutclone_paper (f : DyckWordN n → ℝ) (hf : CloneInvariant n f) :
    10 / 3 * Dminus n f ≤ EminusForm n f ∧ 10 / 3 * DplusPaper n f ≤ EplusPaper n f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [EminusForm, EplusPaper, Dminus, DplusPaper, AplusPaper, Aminus, addCores_zero,
      varSum_zero, dirich_zero]
  refine ⟨cloneRemainder hn f hf, ?_⟩
  have h := cloneRemainder hn (fun x => f (rcDyck n x)) (cloneInvariant_rc hf)
  rw [dirich_rc] at h
  unfold EplusPaper
  rw [DplusPaper_eq, AplusPaper_eq]
  exact h

end AllCut
end DyckCert
