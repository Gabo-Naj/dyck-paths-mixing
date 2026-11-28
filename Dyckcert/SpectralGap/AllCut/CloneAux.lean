/-
Auxiliary facts for Lemma `allcutclone`:
the squared contrasts of short tails, and the action of a clone transposition
on deletion fibres.
-/
import Dyckcert.SpectralGap.AllCut.Fibre
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques Marginals

/-! ## Contrasts against short tails -/

section contr
variable {β : Type*}

lemma contr_of_tail_empty (G : Finset β) (key : β → ℕ) (g : β → ℝ) (x : β)
    (h : tailSet G key x = ∅) : contr G key g x = 0 := by
  unfold contr; rw [h]; simp

lemma contr_of_tail_single (G : Finset β) (key : β → ℕ) (g : β → ℝ) (x y : β)
    (h : tailSet G key x = {y}) : contr G key g x = (g x - g y) ^ 2 / 2 := by
  unfold contr; rw [h]; simp; ring

lemma contr_of_tail_pair [DecidableEq β] (G : Finset β) (key : β → ℕ) (g : β → ℝ)
    (x y z : β) (hyz : y ≠ z) (h : tailSet G key x = {y, z}) :
    contr G key g x = 2 / 3 * (g x - (g y + g z) / 2) ^ 2 := by
  unfold contr; rw [h, card_pair hyz, sum_pair hyz]; norm_num

lemma contr_of_tail_triple [DecidableEq β] (G : Finset β) (key : β → ℕ) (g : β → ℝ)
    (x y z w : β) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (h : tailSet G key x = {y, z, w}) :
    contr G key g x = 3 / 4 * (g x - (g y + g z + g w) / 3) ^ 2 := by
  unfold contr
  have hz : z ∉ ({w} : Finset β) := by simpa using hzw
  have hy : y ∉ ({z, w} : Finset β) := by simp [hyz, hyw]
  rw [h, card_insert_of_notMem hy, card_insert_of_notMem hz, card_singleton,
    sum_insert hy, sum_insert hz, sum_singleton]
  norm_num
  ring

end contr

/-! ## Clone transpositions act on deletion fibres -/

variable {n : ℕ}

lemma upSet_cloneMap (j : Fin n) (x : DyckWordN n) :
    upSet n (cloneMap n j x) = (upSet n x).image (clonePos n j) := by
  ext i
  simp only [mem_upSet, cloneMap_val, cloneSwap_eq_comp, Function.comp_apply, mem_image]
  constructor
  · intro h; exact ⟨clonePos n j i, h, clonePos_apply_self n j i⟩
  · rintro ⟨k, hk, rfl⟩; rwa [clonePos_apply_self]

lemma mem_image_clonePos (j : Fin n) (T : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    i ∈ T.image (clonePos n j) ↔ clonePos n j i ∈ T := by
  simp only [mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩; rwa [clonePos_apply_self]
  · intro h; exact ⟨clonePos n j i, h, clonePos_apply_self n j i⟩

lemma image_clonePos_image (j : Fin n) (T : Finset (Fin (2 * n))) :
    (T.image (clonePos n j)).image (clonePos n j) = T := by
  ext i; rw [mem_image_clonePos, mem_image_clonePos, clonePos_apply_self]

lemma card_image_clonePos (j : Fin n) (T : Finset (Fin (2 * n))) :
    (T.image (clonePos n j)).card = T.card :=
  card_image_of_injective _ (clonePos n j).injective

/-- `τ_j` maps the fibre of `T` onto the fibre of `τ_j T`, moving the added
position by `τ_j`. -/
lemma cloneMap_mem_clique (j : Fin n) {T : Finset (Fin (2 * n))} {x : DyckWordN n}
    {a : Fin (2 * n)} (ha : a ∉ T) (hx : upSet n x = insert a T) :
    clonePos n j a ∉ T.image (clonePos n j) ∧
      upSet n (cloneMap n j x) = insert (clonePos n j a) (T.image (clonePos n j)) := by
  refine ⟨by rw [mem_image_clonePos, clonePos_apply_self]; exact ha, ?_⟩
  rw [upSet_cloneMap, hx, image_insert]

lemma clique_image_clonePos (j : Fin n) (T : Finset (Fin (2 * n))) :
    clique n (T.image (clonePos n j)) = (clique n T).image (cloneMap n j) := by
  ext y
  simp only [mem_clique, mem_image]
  constructor
  · intro h
    refine ⟨cloneMap n j y, ?_, cloneMap_cloneMap n j y⟩
    rw [upSet_cloneMap]
    intro i hi
    rw [mem_image]
    exact ⟨clonePos n j i, h ((mem_image_clonePos j T _).mpr (by rwa [clonePos_apply_self])),
      clonePos_apply_self n j i⟩
  · rintro ⟨x, hx, rfl⟩
    rw [upSet_cloneMap]
    intro i hi
    rw [mem_image_clonePos] at hi
    rw [mem_image]
    exact ⟨clonePos n j i, hx hi, clonePos_apply_self n j i⟩

lemma card_clique_image_clonePos (j : Fin n) (T : Finset (Fin (2 * n))) :
    (clique n (T.image (clonePos n j))).card = (clique n T).card := by
  rw [clique_image_clonePos]
  exact card_image_of_injective _ (cloneMap_involutive n j).injective

end AllCut
end DyckCert
