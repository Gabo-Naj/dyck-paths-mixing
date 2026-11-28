/-
The matroid Poincaré inequality
(`MatroidPoincare.Statement`, taken as a hypothesis) applied to

* the prefix classes `{z : z agrees with x₀ before k}` — the segment matroid
  of the suffix (`exchange_pre`); for `k = 0` this is the Catalan matroid
  itself;
* giving eq. `allcutDU` (`deletionPoincare`) and the suffix-varying half of
  Lemma `allcutbudget` (`prefix_bound`).
-/
import Dyckcert.SpectralGap.AllCut.Cut
import Dyckcert.SpectralGap.AllCut.Assembly
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques Marginals

variable {n : ℕ}

/-- **Exchange for a prefix class.**  The up-step sets of the Dyck words with
a fixed prefix of length `k` are the bases of a matroid (a minor of the
Catalan matroid; for `k = 0` the Catalan matroid). -/
theorem exchange_pre (k : ℕ) (c : Finset (Fin (2 * n))) :
    OneSided.BasisExchange
      ((univ.filter fun z : DyckWordN n => preKey n k z = c).image (upSet n)) := by
  intro B₁ hB₁ B₂ hB₂ x hx
  obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp hB₁
  obtain ⟨z₂, hz₂, rfl⟩ := mem_image.mp hB₂
  simp only [mem_filter, mem_univ, true_and] at hz₁ hz₂
  rw [mem_sdiff] at hx
  obtain ⟨y, hymem, hrank⟩ := OneSided.catalan_exchange_ranks n
    (by rw [card_upSet, card_upSet]) (OneSided.catalan_rank n z₁)
    (OneSided.catalan_rank n z₂) hx.1 hx.2
  have hy₂ : y ∈ upSet n z₂ := (mem_sdiff.mp hymem).1
  have hy₁ : y ∉ upSet n z₁ := (mem_sdiff.mp hymem).2
  have hn : 1 ≤ n := by
    have hpos := Finset.card_pos.mpr ⟨x, hx.1⟩
    rwa [card_upSet] at hpos
  have hcard : (insert y ((upSet n z₁).erase x)).card = n := by
    rw [Finset.card_insert_of_notMem (fun hmem => hy₁ (Finset.mem_of_mem_erase hmem)),
      Finset.card_erase_of_mem hx.1, card_upSet]
    omega
  obtain ⟨z', hz'⟩ := OneSided.exists_dyck_of_rank n _ hcard hrank
  have hagree := (preKey_eq_iff k z₁ z₂).mp (hz₁.trans hz₂.symm)
  have hxk : k ≤ (x : ℕ) := by
    by_contra h
    rw [not_le] at h
    have h1 := (mem_upSet n z₁ x).mp hx.1
    exact hx.2 ((mem_upSet n z₂ x).mpr (by rw [← hagree x h]; exact h1))
  have hyk : k ≤ (y : ℕ) := by
    by_contra h
    rw [not_le] at h
    have h2 := (mem_upSet n z₂ y).mp hy₂
    exact hy₁ ((mem_upSet n z₁ y).mpr (by rw [hagree y h]; exact h2))
  refine ⟨y, hymem, mem_image.mpr ⟨z', mem_filter.mpr ⟨mem_univ _, ?_⟩, hz'⟩⟩
  rw [← hz₁]
  unfold preKey
  rw [hz']
  ext i
  simp only [mem_filter, mem_insert, mem_erase]
  constructor
  · rintro ⟨h | ⟨-, h⟩, hi⟩
    · subst h; omega
    · exact ⟨h, hi⟩
  · rintro ⟨h, hi⟩
    refine ⟨Or.inr ⟨fun hix => ?_, h⟩, hi⟩
    subst hix; omega

/-- The matroid Poincaré inequality on a family of Dyck words whose up-sets
satisfy exchange, transported from `Finset (Fin (2n))` to words. -/
theorem class_poincare (hMP : MatroidPoincare.Statement) (A : Finset (DyckWordN n))
    (hA : A.Nonempty) (hex : OneSided.BasisExchange (A.image (upSet n)))
    (f : DyckWordN n → ℝ) :
    varSum A f ≤ ∑ T ∈ facets (A.image (upSet n)),
      varSum (A.filter fun z => T ⊆ upSet n z) f := by
  have h := hMP (Fin (2 * n)) (A.image (upSet n)) n (hA.image _)
    (by intro B hB; obtain ⟨z, -, rfl⟩ := mem_image.mp hB; exact card_upSet n z)
    hex (OneSided.liftF n f)
  have hinj : Set.InjOn (upSet n) A := fun z₁ _ z₂ _ h => upSet_injective n h
  have hl : (OneSided.liftF n f) ∘ upSet n = f := funext (OneSided.liftF_upSet n f)
  rw [varSum_image A _ hinj, hl] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun T _ => ?_))
  unfold completions
  rw [OneSided.image_filter_subset,
    varSum_image _ _ (hinj.mono (coe_subset.mpr (filter_subset _ _))), hl]

lemma facets_subset_cores (A : Finset (DyckWordN n)) :
    facets (A.image (upSet n)) ⊆ cores n := by
  intro T hT
  simp only [facets, mem_biUnion, mem_image] at hT
  obtain ⟨B, ⟨z, -, rfl⟩, e, he, rfl⟩ := hT
  simp only [cores, mem_powersetCard, subset_univ, true_and]
  rw [card_erase_of_mem he, card_upSet]

lemma Dminus_nonneg (f : DyckWordN n → ℝ) : 0 ≤ Dminus n f :=
  Finset.sum_nonneg fun _ _ => varSum_nonneg _ _

/-- **Eq. `allcutDU`, deletion half**: `D_- ⪰ Q`, from the matroid Poincaré
inequality for the Catalan matroid. -/
theorem deletionPoincare (hMP : MatroidPoincare.Statement) : DeletionPoincare n := by
  intro f
  rcases (univ : Finset (DyckWordN n)).eq_empty_or_nonempty with h | h
  · rw [h, varSum_empty]; exact Dminus_nonneg f
  have hex : OneSided.BasisExchange ((univ : Finset (DyckWordN n)).image (upSet n)) := by
    have := exchange_pre (n := n) 0 ∅
    have hfil : (univ.filter fun z : DyckWordN n => preKey n 0 z = ∅) = univ := by
      ext z; simp [preKey]
    rwa [hfil] at this
  refine (class_poincare hMP univ h hex f).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (facets_subset_cores _)
    (fun _ _ _ => varSum_nonneg _ _)

/-! ## The suffix-varying half of Lemma `allcutbudget` -/

/-- For `x = T + a`, the added position is `a`. -/
lemma addPos_of_insert {T : Finset (Fin (2 * n))} {x : DyckWordN n} {a : Fin (2 * n)}
    (ha : a ∉ T) (hx : upSet n x = insert a T) : addPos n T x = a := by
  unfold addPos
  have : upSet n x \ T = {a} := by
    rw [hx]
    ext i
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · rintro rfl; exact ⟨Or.inl rfl, ha⟩
  rw [this, sum_singleton]

/-- A core facet of a prefix class contributes at most the variance of the
cut-restricted fibre `U_{T,k}`, and only when `T` carries the class prefix. -/
lemma facet_le (k : ℕ) (c : Finset (Fin (2 * n))) (f : DyckWordN n → ℝ)
    (T : Finset (Fin (2 * n)))
    (hT : T ∈ facets ((univ.filter fun z : DyckWordN n => preKey n k z = c).image (upSet n))) :
    varSum ((univ.filter fun z : DyckWordN n => preKey n k z = c).filter
        fun z => T ⊆ upSet n z) f
      ≤ if T.filter (fun i : Fin (2 * n) => (i : ℕ) < k) = c then varSum (fibK n T k) f else 0 := by
  have hψ : 0 ≤ if T.filter (fun i : Fin (2 * n) => (i : ℕ) < k) = c then
      varSum (fibK n T k) f else 0 := by
    split_ifs
    · exact varSum_nonneg _ _
    · exact le_rfl
  simp only [facets, mem_biUnion, mem_image] at hT
  obtain ⟨B, ⟨z, hz, rfl⟩, e, he, rfl⟩ := hT
  simp only [mem_filter, mem_univ, true_and] at hz
  have hn : 1 ≤ n := by
    have hpos := Finset.card_pos.mpr ⟨e, he⟩
    rwa [card_upSet] at hpos
  have hTcard : ((upSet n z).erase e).card = n - 1 := by
    rw [card_erase_of_mem he, card_upSet]
  rcases Nat.lt_or_ge (e : ℕ) k with hek | hke
  · -- the facet misses a prefix up-step: at most one completion in the class
    refine le_trans (le_of_eq (varSum_of_card_le_one _ ?_ f)) hψ
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have hall : ∀ z', z' ∈ ((univ.filter fun z : DyckWordN n => preKey n k z = c).filter
        fun z' => (upSet n z).erase e ⊆ upSet n z') → z' = z := by
      intro z' hz'
      simp only [mem_filter, mem_univ, true_and] at hz'
      have hsub : upSet n z ⊆ upSet n z' := by
        intro i hi
        by_cases hie : i = e
        · subst hie
          have hag := (preKey_eq_iff k z z').mp (hz.trans hz'.1.symm) i hek
          rw [mem_upSet] at hi ⊢
          rw [← hag]; exact hi
        · exact hz'.2 (mem_erase.mpr ⟨hie, hi⟩)
      exact (upSet_injective n (Finset.eq_of_subset_of_card_le hsub
        (by rw [card_upSet, card_upSet]))).symm
    rw [hall a ha, hall b hb]
  · -- the facet keeps the prefix: the completions in the class are `U_{T,k}`
    have hpre : ((upSet n z).erase e).filter (fun i : Fin (2 * n) => (i : ℕ) < k) = c := by
      rw [← hz]
      unfold preKey
      ext i
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, h⟩, hi⟩; exact ⟨h, hi⟩
      · rintro ⟨h, hi⟩; exact ⟨⟨fun hie => by subst hie; omega, h⟩, hi⟩
    rw [if_pos hpre]
    refine le_of_eq (congrArg (fun S => varSum S f) ?_)
    ext z'
    simp only [fibK, mem_filter, mem_univ, true_and, mem_clique]
    constructor
    · rintro ⟨hc, hsub⟩
      refine ⟨hsub, ?_⟩
      obtain ⟨a, haT, hax⟩ := exists_insert_of_mem_clique n hTcard hn
        ((mem_clique n _ z').mpr hsub)
      rw [addPos_of_insert haT hax]
      by_contra hlt
      rw [not_le] at hlt
      have : a ∈ preKey n k z' := by
        unfold preKey; rw [hax]; exact mem_filter.mpr ⟨mem_insert_self _ _, hlt⟩
      rw [hc, ← hpre] at this
      exact haT (mem_filter.mp this).1
    · rintro ⟨hsub, hk⟩
      refine ⟨?_, hsub⟩
      obtain ⟨a, haT, hax⟩ := exists_insert_of_mem_clique n hTcard hn
        ((mem_clique n _ z').mpr hsub)
      rw [addPos_of_insert haT hax] at hk
      rw [← hpre]
      unfold preKey
      rw [hax]
      ext i
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h | h, hi⟩
        · subst h; omega
        · exact ⟨h, hi⟩
      · rintro ⟨h, hi⟩; exact ⟨Or.inr h, hi⟩

/-- **Suffix-varying half of Lemma `allcutbudget`** at cut `k`: fixing the prefix
and varying the suffix, the segment Poincaré bound gives the restricted
deletion fibres `U_{T,k}`, each counted once. -/
theorem prefix_bound (hMP : MatroidPoincare.Statement) (k : ℕ) (f : DyckWordN n → ℝ) :
    ∑ x, (f x - condAvg n (preKey n k) f x) ^ 2 ≤ ∑ T ∈ cores n, varSum (fibK n T k) f := by
  rw [sum_sq_condAvg]
  set ψ : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℝ := fun c T =>
    if T.filter (fun i : Fin (2 * n) => (i : ℕ) < k) = c then varSum (fibK n T k) f
    else 0 with hψdef
  have hψ0 : ∀ c T, 0 ≤ ψ c T := by
    intro c T
    simp only [hψdef]
    split_ifs
    · exact varSum_nonneg _ _
    · exact le_rfl
  have hclass : ∀ c ∈ univ.image (preKey n k),
      varSum (cls (preKey n k) c) f ≤ ∑ T ∈ cores n, ψ c T := by
    intro c hc
    obtain ⟨x₀, -, hx₀⟩ := mem_image.mp hc
    have hA : (cls (preKey n k) c).Nonempty := ⟨x₀, by simp [hx₀]⟩
    refine (class_poincare hMP _ hA (exchange_pre k c) f).trans ?_
    refine le_trans (Finset.sum_le_sum fun T hT => facet_le k c f T hT) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (facets_subset_cores _)
      (fun T _ _ => hψ0 c T)
  refine (Finset.sum_le_sum hclass).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun T _ => ?_
  simp only [hψdef]
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact varSum_nonneg _ _

end AllCut
end DyckCert
