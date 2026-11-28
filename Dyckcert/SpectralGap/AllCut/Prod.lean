/-
Conditional averages and the product
variance inequality (used in the proof of Lemma `allcutbudget`).

`product_variance`: if, inside every class of a key `k0`, the pair of keys
`(k1, k2)` identifies the class with a rectangle (independent "prefix" and
"suffix"), then
`∑ (f − E[f|k0])² ≤ ∑ (f − E[f|k1])² + ∑ (f − E[f|k2])²`.
-/
import Dyckcert.SpectralGap.AllCut.Defs
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Marginals

variable {n : ℕ}

/-- The class of a key value. -/
abbrev cls {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ) (c : κ) :
    Finset (DyckWordN n) :=
  univ.filter fun y => key y = c

lemma condAvg_eq_cls {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    condAvg n key f x = (∑ y ∈ cls key (key x), f y) / (cls key (key x)).card := rfl

/-- The residual sum of squares is the sum of the class variances. -/
lemma sum_sq_condAvg {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) :
    ∑ x, (f x - condAvg n key f x) ^ 2 = ∑ c ∈ univ.image key, varSum (cls key c) f := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image key) (g := key)
    (fun x _ => mem_image_of_mem key (mem_univ x))]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold varSum
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [condAvg_eq_cls]
  have hxc : key x = c := (mem_filter.mp hx).2
  rw [hxc]

/-- **Tower property** on a key-saturated set. -/
lemma sum_condAvg_of_saturated {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (G : Finset (DyckWordN n))
    (hG : ∀ x ∈ G, ∀ y, key y = key x → y ∈ G) :
    ∑ x ∈ G, condAvg n key f x = ∑ x ∈ G, f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := G) (t := G.image key) (g := key)
      (fun x hx => mem_image_of_mem key hx),
    ← Finset.sum_fiberwise_of_maps_to (s := G) (t := G.image key) (g := key)
      (fun x hx => mem_image_of_mem key hx)]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hc
  have hfib : G.filter (fun x => key x = key x₀) = cls key (key x₀) := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hG x₀ hx₀ y h, h⟩⟩
  rw [hfib]
  have hne : (cls key (key x₀)).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨x₀, by simp⟩
  have hcongr : ∀ x ∈ cls key (key x₀), condAvg n key f x
      = (∑ y ∈ cls key (key x₀), f y) / (cls key (key x₀)).card := by
    intro x hx
    rw [condAvg_eq_cls, (mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **Product variance inequality** (two-coordinate Efron–Stein). -/
theorem product_variance {κ0 κ1 κ2 : Type*} [DecidableEq κ0] [DecidableEq κ1]
    [DecidableEq κ2] (k0 : DyckWordN n → κ0) (k1 : DyckWordN n → κ1)
    (k2 : DyckWordN n → κ2)
    (h10 : ∀ x y, k1 x = k1 y → k0 x = k0 y)
    (h20 : ∀ x y, k2 x = k2 y → k0 x = k0 y)
    (hinj : ∀ x y, k1 x = k1 y → k2 x = k2 y → x = y)
    (hrect : ∀ x y, k0 x = k0 y → ∃ z, k1 z = k1 x ∧ k2 z = k2 y)
    (f : DyckWordN n → ℝ) :
    ∑ x, (f x - condAvg n k0 f x) ^ 2
      ≤ ∑ x, (f x - condAvg n k1 f x) ^ 2 + ∑ x, (f x - condAvg n k2 f x) ^ 2 := by
  set P0 := condAvg n k0 f
  set P1 := condAvg n k1 f
  set P2 := condAvg n k2 f
  -- orthogonality of the two fluctuations
  have hkey : ∑ x, (P1 x - P0 x) * (P2 x - P0 x) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image k0) (g := k0)
      (fun x _ => mem_image_of_mem k0 (mem_univ x))]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨x₀, -, rfl⟩ := mem_image.mp hc
    set G := univ.filter fun x => k0 x = k0 x₀ with hGdef
    have hG : ∀ x ∈ G, k0 x = k0 x₀ := fun x hx => (mem_filter.mp hx).2
    have hx₀G : x₀ ∈ G := by simp [hGdef]
    have hNpos : (G.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨x₀, hx₀G⟩)
    set m := (∑ y ∈ G, f y) / G.card with hm
    have hP0 : ∀ x ∈ G, P0 x = m := by
      intro x hx
      change condAvg n k0 f x = m
      rw [condAvg_eq_cls, hG x hx]
    set r : κ1 → ℝ := fun a => (∑ y ∈ cls k1 a, f y) / (cls k1 a).card
    set s : κ2 → ℝ := fun a => (∑ y ∈ cls k2 a, f y) / (cls k2 a).card
    have hP1 : ∀ x, P1 x = r (k1 x) := fun x => rfl
    have hP2 : ∀ x, P2 x = s (k2 x) := fun x => rfl
    have hsat1 : ∀ x ∈ G, ∀ y, k1 y = k1 x → y ∈ G := by
      intro x hx y hy
      simp only [hGdef, mem_filter, mem_univ, true_and]
      rw [h10 y x hy, hG x hx]
    have hsat2 : ∀ x ∈ G, ∀ y, k2 y = k2 x → y ∈ G := by
      intro x hx y hy
      simp only [hGdef, mem_filter, mem_univ, true_and]
      rw [h20 y x hy, hG x hx]
    have ht1 : ∑ x ∈ G, r (k1 x) = ∑ x ∈ G, f x := by
      rw [← sum_condAvg_of_saturated k1 f G hsat1]; rfl
    have ht2 : ∑ x ∈ G, s (k2 x) = ∑ x ∈ G, f x := by
      rw [← sum_condAvg_of_saturated k2 f G hsat2]; rfl
    have hrs := rect_sum_mul G k1 k2 (fun x _ y _ h1 h2 => hinj x y h1 h2)
      (fun x hx y hy => by
        obtain ⟨z, hz1, hz2⟩ := hrect x y (by rw [hG x hx, hG y hy])
        exact ⟨z, hsat1 x hx z hz1, hz1, hz2⟩) r s
    rw [ht1, ht2] at hrs
    have hexp : ∑ x ∈ G, (P1 x - P0 x) * (P2 x - P0 x)
        = ∑ x ∈ G, r (k1 x) * s (k2 x) - m * ∑ x ∈ G, s (k2 x)
          - m * ∑ x ∈ G, r (k1 x) + G.card * m ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      rw [show (G.card : ℝ) * m ^ 2 = ∑ _x ∈ G, m ^ 2 by
        rw [Finset.sum_const, nsmul_eq_mul]]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hP0 x hx, hP1, hP2]
      ring
    rw [hexp, ht1, ht2]
    have hsum : ∑ x ∈ G, r (k1 x) * s (k2 x) = (∑ x ∈ G, f x) ^ 2 / G.card := by
      field_simp
      linarith
    rw [hsum, hm]
    field_simp
    ring
  have hid : ∑ x, (f x - P1 x) ^ 2 + ∑ x, (f x - P2 x) ^ 2 - ∑ x, (f x - P0 x) ^ 2
      = ∑ x, (f x - P1 x - P2 x + P0 x) ^ 2 - 2 * ∑ x, (P1 x - P0 x) * (P2 x - P0 x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hkey, mul_zero, sub_zero] at hid
  have hnn : 0 ≤ ∑ x, (f x - P1 x - P2 x + P0 x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

end AllCut
end DyckCert
