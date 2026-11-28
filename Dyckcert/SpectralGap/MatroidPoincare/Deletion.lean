/-
"Now delete one element" (paper, Appendix A).

* variance bookkeeping for `varSum`;
* the law of total variance over a uniform element `x` of the basis;
* `Var(E[f | x]) ≤ Var(f)/r` from negative correlation;
* the facets of a link are the facets through `x`.
-/
import Dyckcert.SpectralGap.MatroidPoincare.NegCorr
namespace DyckCert
namespace MatroidPoincare

open Finset

section VarSum

variable {β : Type*}

lemma varSum_nonneg (C : Finset β) (g : β → ℝ) : 0 ≤ varSum C g :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma varSum_card_le_one {C : Finset β} (hC : C.card ≤ 1) (g : β → ℝ) : varSum C g = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hC with h0 | h1
  · rw [card_eq_zero.mp h0]; simp [varSum]
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    simp [varSum]

lemma varSum_congr {C : Finset β} {g g' : β → ℝ} (h : ∀ z ∈ C, g z = g' z) :
    varSum C g = varSum C g' := by
  unfold varSum
  rw [sum_congr rfl h]
  exact sum_congr rfl fun z hz => by rw [h z hz]

lemma varSum_image {γ : Type*} [DecidableEq γ] {C : Finset β} {φ : β → γ}
    (hφ : Set.InjOn φ C) (g : γ → ℝ) : varSum (C.image φ) g = varSum C (fun z => g (φ z)) := by
  unfold varSum
  rw [sum_image hφ, sum_image hφ, card_image_of_injOn hφ]

/-- `∑ (a − μ)² = varSum + |C| (mean − μ)²`. -/
lemma sum_sq_sub_eq (C : Finset β) (a : β → ℝ) (μ : ℝ) :
    ∑ z ∈ C, (a z - μ) ^ 2
      = varSum C a + C.card * ((∑ w ∈ C, a w) / C.card - μ) ^ 2 := by
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · rw [card_eq_zero.mp h0]; simp [varSum]
  set m := (∑ w ∈ C, a w) / C.card with hm
  have hcard : (C.card : ℝ) ≠ 0 := by positivity
  have hsum : ∑ z ∈ C, (a z - m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm]
    field_simp
    ring
  have hpt : ∀ z, (a z - μ) ^ 2 = (a z - m) ^ 2 + 2 * (m - μ) * (a z - m) + (m - μ) ^ 2 :=
    fun z => by ring
  simp only [hpt, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [hsum, varSum, ← hm]
  ring

end VarSum

variable {α : Type*} [DecidableEq α]

/-- **Law of total variance** over a uniform element `x` of the basis:
`r · Var(f) = E Var(f | x) + Var(E[f | x])`, unnormalised. -/
lemma total_variance {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r)
    (g : Finset α → ℝ) :
    (r : ℝ) * varSum ℬ g
      = ∑ x ∈ supp ℬ, varSum (star ℬ x) g
        + ∑ x ∈ supp ℬ, ((star ℬ x).card : ℝ) *
            ((∑ B ∈ star ℬ x, g B) / (star ℬ x).card - (∑ B ∈ ℬ, g B) / ℬ.card) ^ 2 := by
  rw [← sum_add_distrib]
  have h1 : (r : ℝ) * varSum ℬ g
      = ∑ B ∈ ℬ, ∑ _x ∈ B, (g B - (∑ B ∈ ℬ, g B) / ℬ.card) ^ 2 := by
    rw [varSum, mul_sum]
    exact sum_congr rfl fun B hB => by rw [sum_const, nsmul_eq_mul, hr B hB]
  rw [h1, ← sum_star_swap ℬ (fun _ B => (g B - (∑ B ∈ ℬ, g B) / ℬ.card) ^ 2)]
  exact sum_congr rfl fun x _ => sum_sq_sub_eq _ _ _

/-- **`Var(E[f | x]) ≤ Var(f)/r`**, unnormalised (paper: "the mean square of its
average over `B` is at most `E[g(x)²]/r`", then Cauchy–Schwarz). -/
lemma var_cond_le {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r)
    (hex : OneSided.BasisExchange ℬ) (g : Finset α → ℝ) :
    ∑ x ∈ supp ℬ, ((star ℬ x).card : ℝ) *
        ((∑ B ∈ star ℬ x, g B) / (star ℬ x).card - (∑ B ∈ ℬ, g B) / ℬ.card) ^ 2
      ≤ varSum ℬ g := by
  set μ := (∑ B ∈ ℬ, g B) / ℬ.card with hμ
  set c : α → ℝ := fun x => (∑ B ∈ star ℬ x, g B) / (star ℬ x).card - μ with hc
  set F : Finset α → ℝ := fun B => g B - μ with hF
  -- (i) `n_x c_x = ∑_{B ∋ x} F B`
  have hi : ∀ x, ((star ℬ x).card : ℝ) * c x = ∑ B ∈ star ℬ x, F B := by
    intro x
    rcases Nat.eq_zero_or_pos (star ℬ x).card with h0 | hpos
    · rw [card_eq_zero.mp h0]; simp
    have hn : ((star ℬ x).card : ℝ) ≠ 0 := by positivity
    rw [hF, hc]
    simp only
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  set A := ∑ x ∈ supp ℬ, ((star ℬ x).card : ℝ) * c x ^ 2 with hA
  -- (ii) `A = ∑_B F B ∑_{x ∈ B} c x`
  have hii : A = ∑ B ∈ ℬ, F B * ∑ x ∈ B, c x := by
    have : A = ∑ x ∈ supp ℬ, ∑ B ∈ star ℬ x, c x * F B := by
      rw [hA]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum, ← hi]; ring
    rw [this, sum_star_swap ℬ (fun x B => c x * F B)]
    exact sum_congr rfl fun B _ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  -- (iii) `c` is centred
  have hiii : S1 ℬ c = 0 := by
    rw [S1_eq]
    rw [sum_congr rfl fun x _ => hi x, sum_star_swap ℬ (fun _ B => F B)]
    have : ∑ B ∈ ℬ, ∑ _x ∈ B, F B = (r : ℝ) * ∑ B ∈ ℬ, F B := by
      rw [mul_sum]
      exact sum_congr rfl fun B hB => by rw [sum_const, nsmul_eq_mul, hr B hB]
    rw [this, hF]
    simp only
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hμ]
    rcases Nat.eq_zero_or_pos ℬ.card with h0 | hpos
    · rw [card_eq_zero.mp h0]; simp
    have hN : (ℬ.card : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  -- (iv) negative correlation: `∑_B (∑_{x∈B} c)² ≤ A`
  have hiv : ∑ B ∈ ℬ, (∑ x ∈ B, c x) ^ 2 ≤ A := by
    have h1 := nc_all r ℬ hr hex c hiii
    have h2 : ∑ B ∈ ℬ, ∑ x ∈ B, c x ^ 2 = A := by
      have := S1_eq ℬ (fun x => c x ^ 2)
      rw [S1] at this
      rw [this, hA]
    rw [S2] at h1
    simp only [pairSum, sum_sub_distrib] at h1
    linarith
  -- (v) expand a square
  have hv : 0 ≤ ∑ B ∈ ℬ, (F B - ∑ x ∈ B, c x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ B ∈ ℬ, (F B - ∑ x ∈ B, c x) ^ 2
      = varSum ℬ g - 2 * A + ∑ B ∈ ℬ, (∑ x ∈ B, c x) ^ 2 := by
    rw [hii, varSum, ← hμ, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun B _ => by rw [hF]; ring
  linarith

/-! ### Facets of a link are the facets through `x` -/

lemma mem_facets {ℬ : Finset (Finset α)} {T : Finset α} :
    T ∈ facets ℬ ↔ ∃ B ∈ ℬ, ∃ e ∈ B, B.erase e = T := by
  simp [facets]

lemma insert_erase_erase {B : Finset α} {x e : α} (hx : x ∈ B) (hxe : x ≠ e) :
    insert x ((B.erase x).erase e) = B.erase e := by
  rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨hxe, hx⟩)]

lemma not_mem_of_mem_facets_link {ℬ : Finset (Finset α)} {x : α} {T : Finset α}
    (hT : T ∈ facets (link ℬ x)) : x ∉ T := by
  obtain ⟨B', hB', e, _, rfl⟩ := mem_facets.mp hT
  obtain ⟨B, _, rfl⟩ := mem_image.mp hB'
  intro h
  exact notMem_erase x B (mem_of_mem_erase h)

lemma facets_link_image (ℬ : Finset (Finset α)) (x : α) :
    (facets (link ℬ x)).image (insert x) = (facets ℬ).filter (fun T => x ∈ T) := by
  ext T
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨T', hT', rfl⟩
    obtain ⟨B', hB', e, he, rfl⟩ := mem_facets.mp hT'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    rw [mem_star] at hB
    rw [mem_erase] at he
    rw [insert_erase_erase hB.2 (Ne.symm he.1)]
    exact ⟨mem_facets.mpr ⟨B, hB.1, e, he.2, rfl⟩, mem_erase.mpr ⟨Ne.symm he.1, hB.2⟩⟩
  · rintro ⟨hT, hxT⟩
    obtain ⟨B, hB, e, he, rfl⟩ := mem_facets.mp hT
    rw [mem_erase] at hxT
    refine ⟨(B.erase x).erase e, ?_, insert_erase_erase hxT.2 hxT.1⟩
    refine mem_facets.mpr ⟨B.erase x, ?_, e, mem_erase.mpr ⟨Ne.symm hxT.1, he⟩, rfl⟩
    exact mem_image.mpr ⟨B, mem_star.mpr ⟨hB, hxT.2⟩, rfl⟩

lemma varSum_completions_link (ℬ : Finset (Finset α)) (x : α) (g : Finset α → ℝ)
    {T : Finset α} (hxT : x ∉ T) :
    varSum (completions (link ℬ x) T) (fun B' => g (insert x B'))
      = varSum (completions ℬ (insert x T)) g := by
  have h1 : completions (link ℬ x) T
      = ((star ℬ x).filter (fun B => T ⊆ B.erase x)).image (fun B => B.erase x) := by
    rw [completions, link, filter_image]
  have hinj : Set.InjOn (fun B : Finset α => B.erase x)
      ((star ℬ x).filter (fun B => T ⊆ B.erase x) : Set (Finset α)) :=
    (erase_injOn_star ℬ x).mono (by intro B hB; exact (mem_filter.mp hB).1)
  rw [h1, varSum_image hinj]
  have h2 : (star ℬ x).filter (fun B => T ⊆ B.erase x) = completions ℬ (insert x T) := by
    ext B
    simp only [mem_filter, mem_star, completions, insert_subset_iff]
    constructor
    · rintro ⟨⟨hB, hxB⟩, hT⟩
      exact ⟨hB, hxB, hT.trans (erase_subset x B)⟩
    · rintro ⟨hB, hxB, hT⟩
      refine ⟨⟨hB, hxB⟩, fun y hy => mem_erase.mpr ⟨fun h => hxT (h ▸ hy), hT hy⟩⟩
  rw [h2]
  apply varSum_congr
  intro B hB
  simp only [completions, mem_filter, insert_subset_iff] at hB
  rw [insert_erase hB.2.1]

/-- The facet sum of the link at `x` is the facet sum over facets through `x`. -/
lemma facetSum_link (ℬ : Finset (Finset α)) (x : α) (g : Finset α → ℝ) :
    ∑ T ∈ facets (link ℬ x), varSum (completions (link ℬ x) T) (fun B' => g (insert x B'))
      = ∑ T ∈ (facets ℬ).filter (fun T => x ∈ T), varSum (completions ℬ T) g := by
  have hinj : Set.InjOn (insert x) (facets (link ℬ x) : Set (Finset α)) := by
    intro T₁ h₁ T₂ h₂ he
    rw [← erase_insert (not_mem_of_mem_facets_link h₁),
      ← erase_insert (not_mem_of_mem_facets_link h₂), he]
  rw [← facets_link_image, sum_image hinj]
  exact sum_congr rfl fun T hT => varSum_completions_link ℬ x g (not_mem_of_mem_facets_link hT)

lemma facets_subset_supp {ℬ : Finset (Finset α)} {T : Finset α} (hT : T ∈ facets ℬ) :
    T ⊆ supp ℬ := by
  obtain ⟨B, hB, e, _, rfl⟩ := mem_facets.mp hT
  exact (erase_subset e B).trans (subset_supp hB)

lemma card_of_mem_facets {ℬ : Finset (Finset α)} {r : ℕ} (hr : ∀ B ∈ ℬ, B.card = r)
    {T : Finset α} (hT : T ∈ facets ℬ) : T.card = r - 1 := by
  obtain ⟨B, hB, e, he, rfl⟩ := mem_facets.mp hT
  rw [card_erase_of_mem he, hr B hB]

/-- **The deletion inequality** (paper eq. (deletion)), in every rank, for every
equicardinal exchange family (empty allowed): `varSum ℬ g ≤ ∑_T varSum (C_T) g`. -/
theorem deletion (r : ℕ) : ∀ ℬ : Finset (Finset α), (∀ B ∈ ℬ, B.card = r) →
    OneSided.BasisExchange ℬ → ∀ g : Finset α → ℝ,
      varSum ℬ g ≤ ∑ T ∈ facets ℬ, varSum (completions ℬ T) g := by
  induction r with
  | zero =>
    intro ℬ hr _ g
    have hcard : ℬ.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      rw [card_eq_zero.mp (hr a ha), card_eq_zero.mp (hr b hb)]
    rw [varSum_card_le_one hcard]
    exact sum_nonneg fun T _ => varSum_nonneg _ _
  | succ n ih =>
    intro ℬ hr hex g
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      -- rank one: the only facet is `∅`, whose completions are all of `ℬ`
      rcases ℬ.eq_empty_or_nonempty with h0 | ⟨B, hB⟩
      · rw [h0]; simp [varSum, facets]
      have hmem : (∅ : Finset α) ∈ facets ℬ := by
        obtain ⟨a, ha⟩ := card_eq_one.mp (hr B hB)
        exact mem_facets.mpr ⟨B, hB, a, by rw [ha]; exact mem_singleton_self a, by rw [ha]; simp⟩
      have hcomp : completions ℬ ∅ = ℬ := by
        rw [completions]
        exact filter_true_of_mem fun B _ => empty_subset B
      calc varSum ℬ g = varSum (completions ℬ ∅) g := by rw [hcomp]
        _ ≤ ∑ T ∈ facets ℬ, varSum (completions ℬ T) g :=
          single_le_sum (f := fun T => varSum (completions ℬ T) g)
            (fun T _ => varSum_nonneg _ _) hmem
    · -- rank `n + 1 ≥ 2`
      have htv := total_variance hr g
      have hvc := var_cond_le hr hex g
      have hlinks : ∀ x ∈ supp ℬ, varSum (star ℬ x) g ≤
          ∑ T ∈ (facets ℬ).filter (fun T => x ∈ T), varSum (completions ℬ T) g := by
        intro x _
        have h1 : varSum (star ℬ x) g = varSum (link ℬ x) (fun B' => g (insert x B')) := by
          rw [link, varSum_image (erase_injOn_star ℬ x)]
          apply varSum_congr
          intro B hB
          rw [insert_erase (mem_star.mp hB).2]
        have hrl : ∀ B ∈ link ℬ x, B.card = n := by
          intro B hB
          rw [link_card hr x B hB, Nat.add_sub_cancel]
        rw [h1, ← facetSum_link ℬ x g]
        exact ih (link ℬ x) hrl (link_exchange hex x) _
      have hsum := sum_le_sum hlinks
      rw [sum_swap (supp ℬ) (facets ℬ) (fun T hT => facets_subset_supp hT)
        (fun _ T => varSum (completions ℬ T) g)] at hsum
      have hcount : ∑ T ∈ facets ℬ, ∑ _x ∈ T, varSum (completions ℬ T) g
          = (n : ℝ) * ∑ T ∈ facets ℬ, varSum (completions ℬ T) g := by
        rw [mul_sum]
        refine sum_congr rfl fun T hT => ?_
        rw [sum_const, nsmul_eq_mul, card_of_mem_facets hr hT, Nat.add_sub_cancel]
      rw [hcount] at hsum
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      push_cast at htv
      refine le_of_mul_le_mul_left ?_ hnpos
      linarith

end MatroidPoincare
end DyckCert
