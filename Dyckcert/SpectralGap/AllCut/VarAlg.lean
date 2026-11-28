/-
Finite variance algebra.

Everything here is about an arbitrary finite family `G : Finset β` and a
function `g : β → ℝ`, with the unnormalised variance `MatroidPoincare.varSum`.

* `varSum_eq`        : `V_G = ∑ g² − (∑ g)² / |G|`.
* `varSum_insert`    : adding one point (the recursion behind the paper's
  contrast basis `v_j`, eq. `allcutcontrasts`).
* `varSum_eq_sum_contr` : the Helmert decomposition along an injective key:
  `V_G = ∑_{x ∈ G} contr x`, where `contr x` is the squared contrast of `g x`
  against the mean of the values with larger key.
* `sum_cuts_varSum`  : summing the variances of the key-suffixes `{key ≥ k}`
  over the cuts `k = 0, …, N` weighs each contrast by `key + 1`.
* `rect_sum_mul`     : the product (rectangle) identity used for the product
  variance inequality.
-/
import Dyckcert.SpectralGap.Statements
import Dyckcert.SpectralGap.Sectors
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare

variable {β : Type*}

lemma varSum_nonneg (C : Finset β) (g : β → ℝ) : 0 ≤ varSum C g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma varSum_eq (C : Finset β) (g : β → ℝ) :
    varSum C g = ∑ z ∈ C, g z ^ 2 - (∑ z ∈ C, g z) ^ 2 / C.card := by
  unfold varSum
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have h1 : ∑ z ∈ C, (g z - (∑ w ∈ C, g w) / C.card) ^ 2
        = ∑ z ∈ C, g z ^ 2 - 2 * ((∑ w ∈ C, g w) / C.card) * ∑ z ∈ C, g z
          + C.card * ((∑ w ∈ C, g w) / C.card) ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
      rw [Finset.mul_sum]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h1]
    field_simp
    ring

lemma varSum_empty (g : β → ℝ) : varSum (∅ : Finset β) g = 0 := by simp [varSum]

/-- A family with at most one element has zero variance. -/
lemma varSum_of_card_le_one (C : Finset β) (hC : C.card ≤ 1) (g : β → ℝ) :
    varSum C g = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hC with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, varSum_empty]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simp [varSum]

/-- Adding one point `a` to `s`. -/
lemma varSum_insert [DecidableEq β] (s : Finset β) (a : β) (ha : a ∉ s) (g : β → ℝ) :
    varSum (insert a s) g = varSum s g +
      (s.card : ℝ) / (s.card + 1) * (g a - (∑ z ∈ s, g z) / s.card) ^ 2 := by
  rw [varSum_eq, varSum_eq, sum_insert ha, sum_insert ha, card_insert_of_notMem ha]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have hc1 : (s.card : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-! ## The Helmert (contrast) decomposition along an injective key -/

/-- The elements of `G` with larger key than `x`. -/
def tailSet (G : Finset β) (key : β → ℕ) (x : β) : Finset β :=
  G.filter fun y => key x < key y

/-- The squared contrast of `g x` against the mean of `g` on `tailSet G key x`
(the paper's `⟨v_j, f⟩²`, eq. `allcutcontrasts`). -/
noncomputable def contr (G : Finset β) (key : β → ℕ) (g : β → ℝ) (x : β) : ℝ :=
  ((tailSet G key x).card : ℝ) / ((tailSet G key x).card + 1) *
    (g x - (∑ z ∈ tailSet G key x, g z) / (tailSet G key x).card) ^ 2

lemma contr_nonneg (G : Finset β) (key : β → ℕ) (g : β → ℝ) (x : β) :
    0 ≤ contr G key g x := by
  unfold contr
  positivity

/-- **Helmert decomposition**: `V_G = ∑_{x ∈ G} contr x`. -/
theorem varSum_eq_sum_contr (key : β → ℕ) (g : β → ℝ) :
    ∀ G : Finset β, Set.InjOn key G → varSum G g = ∑ x ∈ G, contr G key g x := by
  classical
  intro G
  induction G using Finset.strongInduction with
  | H G ih =>
    intro hinj
    rcases G.eq_empty_or_nonempty with rfl | hne
    · simp [varSum]
    obtain ⟨a, ha, hmin⟩ := G.exists_min_image key hne
    have hlt : ∀ y ∈ G, y ≠ a → key a < key y := by
      intro y hy hya
      refine lt_of_le_of_ne (hmin y hy) fun h => hya ?_
      exact hinj hy ha h.symm
    have htail_a : tailSet G key a = G.erase a := by
      ext y
      simp only [tailSet, mem_filter, mem_erase]
      constructor
      · rintro ⟨hy, hlt'⟩
        exact ⟨fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt', hy⟩
      · rintro ⟨hya, hy⟩
        exact ⟨hy, hlt y hy hya⟩
    have htail : ∀ x ∈ G.erase a, tailSet G key x = tailSet (G.erase a) key x := by
      intro x hx
      ext y
      simp only [tailSet, mem_filter, mem_erase]
      constructor
      · rintro ⟨hy, hxy⟩
        refine ⟨⟨fun h => ?_, hy⟩, hxy⟩
        rw [h] at hxy
        exact absurd (hlt x (mem_of_mem_erase hx) (ne_of_mem_erase hx))
          (not_lt.mpr hxy.le)
      · rintro ⟨⟨_, hy⟩, hxy⟩
        exact ⟨hy, hxy⟩
    have hG : G = insert a (G.erase a) := (insert_erase ha).symm
    have hih := ih (G.erase a) (erase_ssubset ha)
      (hinj.mono (by simp only [coe_erase]; exact Set.sdiff_subset))
    have hv : varSum G g = varSum (G.erase a) g + contr G key g a := by
      conv_lhs => rw [hG]
      rw [varSum_insert _ _ (notMem_erase a G)]
      unfold contr
      rw [htail_a]
    rw [hv, hih, ← add_sum_erase G _ ha, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by unfold contr; rw [htail x hx]

lemma tailSet_filter_ge (G : Finset β) (key : β → ℕ) (k : ℕ) (x : β) (hx : k ≤ key x) :
    tailSet (G.filter fun y => k ≤ key y) key x = tailSet G key x := by
  ext y
  simp only [tailSet, mem_filter]
  constructor
  · rintro ⟨⟨hy, _⟩, h⟩; exact ⟨hy, h⟩
  · rintro ⟨hy, h⟩; exact ⟨⟨hy, by omega⟩, h⟩

/-- **Summing over the cuts.**  The variance of the key-suffix `{key ≥ k}`,
summed over `k = 0, …, N`, weighs the contrast at `x` by `key x + 1`. -/
theorem sum_cuts_varSum (key : β → ℕ) (g : β → ℝ) (G : Finset β)
    (hinj : Set.InjOn key G) (N : ℕ) (hN : ∀ x ∈ G, key x ≤ N) :
    ∑ k ∈ range (N + 1), varSum (G.filter fun y => k ≤ key y) g
      = ∑ x ∈ G, ((key x : ℝ) + 1) * contr G key g x := by
  have h1 : ∀ k ∈ range (N + 1), varSum (G.filter fun y => k ≤ key y) g
      = ∑ x ∈ G, if k ≤ key x then contr G key g x else 0 := by
    intro k _
    rw [varSum_eq_sum_contr key g _ (hinj.mono (coe_subset.mpr (filter_subset _ _))),
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by
      split_ifs with h
      · unfold contr
        rw [tailSet_filter_ge G key k x h]
      · rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hset : (range (N + 1)).filter (fun k => k ≤ key x) = range (key x + 1) := by
    ext k
    simp only [mem_filter, mem_range]
    have := hN x hx
    omega
  rw [hset, card_range]
  push_cast
  ring

/-! ## Pair form, transport, rectangles -/

/-- `|G| · V_G = ½ ∑_{x,y ∈ G} (g x − g y)²`. -/
lemma card_mul_varSum (G : Finset β) (g : β → ℝ) :
    (G.card : ℝ) * varSum G g = (∑ x ∈ G, ∑ y ∈ G, (g x - g y) ^ 2) / 2 := by
  rw [varSum_eq]
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  have hc : (G.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have h2 : ∑ x ∈ G, ∑ y ∈ G, (g x - g y) ^ 2
      = 2 * (G.card * ∑ x ∈ G, g x ^ 2) - 2 * (∑ x ∈ G, g x) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    rw [sq (∑ x ∈ G, g x), Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    have hB : ∑ x ∈ G, ∑ y ∈ G, 2 * g x * g y = ∑ x ∈ G, ∑ y ∈ G, 2 * (g x * g y) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hA : ∑ x ∈ G, 2 * ((G.card : ℝ) * g x ^ 2) = 2 * ∑ x ∈ G, (G.card : ℝ) * g x ^ 2 := by
      rw [Finset.mul_sum]
    rw [hB, hA]
    ring
  rw [h2]
  field_simp

/-- Transport of `varSum` along a map injective on `A`. -/
lemma varSum_image {γ : Type*} [DecidableEq γ] (A : Finset β) (e : β → γ)
    (he : Set.InjOn e A) (G : γ → ℝ) :
    varSum (A.image e) G = varSum A (G ∘ e) := by
  unfold varSum
  rw [Finset.sum_image he, Finset.sum_image he, Finset.card_image_of_injOn he]
  rfl

/-- **Rectangle identity.**  If `x ↦ (p x, q x)` maps `G` bijectively onto the
rectangle `p(G) × q(G)` (injective, and every pair of coordinates is
realised), then `|G| ∑ r(p)s(q) = (∑ r(p)) (∑ s(q))`. -/
theorem rect_sum_mul {α γ : Type*} (G : Finset β)
    (p : β → α) (q : β → γ)
    (hinj : ∀ x ∈ G, ∀ y ∈ G, p x = p y → q x = q y → x = y)
    (hrect : ∀ x ∈ G, ∀ y ∈ G, ∃ z ∈ G, p z = p x ∧ q z = q y)
    (r : α → ℝ) (s : γ → ℝ) :
    (G.card : ℝ) * ∑ x ∈ G, r (p x) * s (q x)
      = (∑ x ∈ G, r (p x)) * (∑ x ∈ G, s (q x)) := by
  classical
  set A := G.image p
  set B := G.image q
  have hbij : ∀ F : α × γ → ℝ, ∑ x ∈ G, F (p x, q x) = ∑ ab ∈ A ×ˢ B, F ab := by
    intro F
    refine Finset.sum_bij (fun x _ => (p x, q x)) ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem p hx, mem_image_of_mem q hx⟩
    · intro x hx y hy h
      simp only [Prod.mk.injEq] at h
      exact hinj x hx y hy h.1 h.2
    · intro ab hab
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      obtain ⟨x, hx, hpx⟩ := mem_image.mp ha
      obtain ⟨y, hy, hqy⟩ := mem_image.mp hb
      obtain ⟨z, hz, hz1, hz2⟩ := hrect x hx y hy
      exact ⟨z, hz, by rw [hz1, hz2, hpx, hqy]⟩
    · intro x _; rfl
  have hcard : (G.card : ℝ) = A.card * B.card := by
    have h := hbij (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_product] at h
    rw [h]; push_cast; ring
  have e1 := hbij (fun ab => r ab.1 * s ab.2)
  have e2 := hbij (fun ab => r ab.1)
  have e3 := hbij (fun ab => s ab.2)
  simp only at e1 e2 e3
  rw [e1, e2, e3, hcard, Finset.sum_product, Finset.sum_product, Finset.sum_product]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end AllCut
end DyckCert
