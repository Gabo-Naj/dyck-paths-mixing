/-
Combinatorial basics for basis families satisfying the basis-exchange
property (paper, Appendix A, "The matroid step, from scratch").

* `supp`, `star`, `link`: the support, the bases through `x`, and the link
  (contraction) at `x`.
* `sum_swap`: swapping `∑_{x ∈ U} ∑_{T ∋ x}` with `∑_T ∑_{x ∈ T}`.
* The link of an equicardinal exchange family is again one (rank `r - 1`).
* `exists_common_of_pair`: the augmentation fact behind the parallel classes.
-/
import Dyckcert.SpectralGap.Statements
namespace DyckCert
namespace MatroidPoincare

open Finset

variable {α : Type*} [DecidableEq α]

/-- The elements occurring in some basis. -/
def supp (ℬ : Finset (Finset α)) : Finset α := ℬ.biUnion id

/-- The star of `x`: the bases containing `x`. -/
def star (ℬ : Finset (Finset α)) (x : α) : Finset (Finset α) := ℬ.filter fun B => x ∈ B

/-- The link (contraction) at `x`: `{B \ {x} : x ∈ B ∈ ℬ}`. -/
def link (ℬ : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (star ℬ x).image fun B => B.erase x

lemma subset_supp {ℬ : Finset (Finset α)} {B : Finset α} (hB : B ∈ ℬ) : B ⊆ supp ℬ :=
  fun _ hx => mem_biUnion.mpr ⟨B, hB, hx⟩

lemma mem_supp {ℬ : Finset (Finset α)} {x : α} : x ∈ supp ℬ ↔ ∃ B ∈ ℬ, x ∈ B := by
  simp [supp]

lemma mem_star {ℬ : Finset (Finset α)} {x : α} {B : Finset α} :
    B ∈ star ℬ x ↔ B ∈ ℬ ∧ x ∈ B := by
  simp [star]

/-- Swap a double sum over a family of subsets of `U`. -/
lemma sum_swap {β : Type*} [AddCommMonoid β] (U : Finset α) (𝒯 : Finset (Finset α))
    (h𝒯 : ∀ T ∈ 𝒯, T ⊆ U) (f : α → Finset α → β) :
    ∑ x ∈ U, ∑ T ∈ 𝒯.filter (fun T => x ∈ T), f x T = ∑ T ∈ 𝒯, ∑ x ∈ T, f x T := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h𝒯 T hT h, h⟩⟩

/-- The swap for the stars of a basis family. -/
lemma sum_star_swap {β : Type*} [AddCommMonoid β] (ℬ : Finset (Finset α))
    (f : α → Finset α → β) :
    ∑ x ∈ supp ℬ, ∑ B ∈ star ℬ x, f x B = ∑ B ∈ ℬ, ∑ x ∈ B, f x B :=
  sum_swap (supp ℬ) ℬ (fun _ hB => subset_supp hB) f

lemma erase_injOn_star (ℬ : Finset (Finset α)) (x : α) :
    Set.InjOn (fun B : Finset α => B.erase x) (star ℬ x : Set (Finset α)) := by
  intro B₁ h₁ B₂ h₂ he
  rw [mem_coe, mem_star] at h₁ h₂
  simp only at he
  rw [← insert_erase h₁.2, ← insert_erase h₂.2, he]

lemma card_link (ℬ : Finset (Finset α)) (x : α) : (link ℬ x).card = (star ℬ x).card :=
  card_image_of_injOn (erase_injOn_star ℬ x)

lemma link_card {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r) (x : α) :
    ∀ B ∈ link ℬ x, B.card = r - 1 := by
  intro B' hB'
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
  rw [mem_star] at hB
  rw [card_erase_of_mem hB.2, hr B hB.1]

lemma link_exchange {ℬ : Finset (Finset α)} (hex : OneSided.BasisExchange ℬ) (x : α) :
    OneSided.BasisExchange (link ℬ x) := by
  intro B₁' h₁ B₂' h₂ y hy
  obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp h₁
  obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp h₂
  rw [mem_star] at hB₁ hB₂
  rw [mem_sdiff, mem_erase, mem_erase] at hy
  have hy2 : y ∉ B₂ := fun h => hy.2 ⟨hy.1.1, h⟩
  obtain ⟨z, hz, hzB⟩ := hex B₁ hB₁.1 B₂ hB₂.1 y (mem_sdiff.mpr ⟨hy.1.2, hy2⟩)
  rw [mem_sdiff] at hz
  have hzx : z ≠ x := fun h => hz.2 (h ▸ hB₁.2)
  refine ⟨z, ?_, ?_⟩
  · rw [mem_sdiff, mem_erase, mem_erase]
    exact ⟨⟨hzx, hz.1⟩, fun h => hz.2 h.2⟩
  · refine mem_image.mpr ⟨insert z (B₁.erase y), ?_, ?_⟩
    · rw [mem_star]
      exact ⟨hzB, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hy.1.1 h.symm, hB₁.2⟩)⟩
    · rw [erase_insert_of_ne hzx, erase_right_comm]

/-- **Augmentation behind the parallel classes** (paper: "if two elements can
occur together, at least one can be added to a third element by itself").
If a basis contains two distinct elements `x, z`, then any element `y` of some
basis lies in a common basis with `x` or with `z`. -/
lemma exists_common_of_pair {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r)
    (hex : OneSided.BasisExchange ℬ) {B : Finset α} (hB : B ∈ ℬ) {x z : α}
    (hx : x ∈ B) (hz : z ∈ B) (hxz : x ≠ z) {y : α} (hy : ∃ B' ∈ ℬ, y ∈ B') :
    ∃ C ∈ ℬ, y ∈ C ∧ (x ∈ C ∨ z ∈ C) := by
  by_cases hyB : y ∈ B
  · exact ⟨B, hB, hyB, Or.inl hx⟩
  have hne : (star ℬ y).Nonempty := by
    obtain ⟨B', hB', hyB'⟩ := hy
    exact ⟨B', mem_star.mpr ⟨hB', hyB'⟩⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image (star ℬ y) (fun C => (C ∩ B).card) hne
  rw [mem_star] at hC
  -- every element of `C` other than `y` lies in `B`
  have hsub : C.erase y ⊆ B := by
    intro w hw
    rw [mem_erase] at hw
    by_contra hwB
    obtain ⟨v, hv, hvC⟩ := hex C hC.1 B hB w (mem_sdiff.mpr ⟨hw.2, hwB⟩)
    rw [mem_sdiff] at hv
    have hmem : insert v (C.erase w) ∈ star ℬ y :=
      mem_star.mpr ⟨hvC, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hw.1 h.symm, hC.2⟩)⟩
    have hle := hmax _ hmem
    have hEq : insert v (C.erase w) ∩ B = insert v (C ∩ B) := by
      ext a
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨h1 | ⟨_, h2⟩, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h2, h3⟩
      · rintro (h1 | ⟨h2, h3⟩)
        · exact ⟨Or.inl h1, h1 ▸ hv.1⟩
        · exact ⟨Or.inr ⟨fun h => hwB (h ▸ h3), h2⟩, h3⟩
    rw [hEq, card_insert_of_notMem (fun h => hv.2 (mem_inter.mp h).1)] at hle
    omega
  by_contra hcon
  push Not at hcon
  have hxC : x ∉ C := (hcon C hC.1 hC.2).1
  have hzC : z ∉ C := (hcon C hC.1 hC.2).2
  have hsub2 : C.erase y ⊆ (B.erase x).erase z := by
    intro w hw
    have hwC : w ∈ C := (mem_erase.mp hw).2
    refine mem_erase.mpr ⟨fun h => hzC (h ▸ hwC), mem_erase.mpr ⟨fun h => hxC (h ▸ hwC), ?_⟩⟩
    exact hsub hw
  have h1 := card_le_card hsub2
  have hzx : z ∈ B.erase x := mem_erase.mpr ⟨fun h => hxz h.symm, hz⟩
  rw [card_erase_of_mem hC.2, card_erase_of_mem hzx, card_erase_of_mem hx, hr B hB,
    hr C hC.1] at h1
  have h2 := card_erase_of_mem hx
  have h3 : 0 < (B.erase x).card := card_pos.mpr ⟨z, hzx⟩
  rw [h2, hr B hB] at h3
  omega

/-- Two distinct elements lie in a common basis. -/
def Cooc (ℬ : Finset (Finset α)) (x y : α) : Prop := ∃ B ∈ ℬ, x ∈ B ∧ y ∈ B ∧ x ≠ y

/-- **Connectivity** (paper: "the transition graph of the averaging operator is
connected"): in rank `≥ 2`, any two support elements are equal, co-occur, or
both co-occur with a third. -/
lemma cooc_conn {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r)
    (hex : OneSided.BasisExchange ℬ) (hr2 : 2 ≤ r) {x y : α} (hx : x ∈ supp ℬ)
    (hy : y ∈ supp ℬ) :
    x = y ∨ Cooc ℬ x y ∨ ∃ z, Cooc ℬ x z ∧ Cooc ℬ z y := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  by_cases hc : Cooc ℬ x y
  · exact Or.inr (Or.inl hc)
  right; right
  obtain ⟨B, hB, hxB⟩ := mem_supp.mp hx
  have hpos : 0 < (B.erase x).card := by
    rw [card_erase_of_mem hxB, hr B hB]; omega
  obtain ⟨z, hz⟩ := card_pos.mp hpos
  rw [mem_erase] at hz
  obtain ⟨C, hC, hyC, hxC | hzC⟩ :=
    exists_common_of_pair hr hex hB hxB hz.2 (fun h => hz.1 h.symm) (mem_supp.mp hy)
  · exact absurd ⟨C, hC, hxC, hyC, hxy⟩ hc
  · have hzy : z ≠ y := by
      rintro rfl
      exact hc ⟨B, hB, hxB, hz.2, hxy⟩
    exact ⟨z, ⟨B, hB, hxB, hz.2, fun h => hz.1 h.symm⟩, ⟨C, hC, hzC, hyC, hzy⟩⟩

end MatroidPoincare
end DyckCert
