/-
Paper §`sec:oneside`: the one-sided (prefix) entropy factorization, from the
Cryan–Guo–Mousa entropy contraction at abstract-matroid generality.

* §1  Abstract entropy `entA` over any finite family, its transport along
  `upSet`, and the statement `CGMContraction` of the CGM entropy contraction
  for an abstract finite basis family satisfying the exchange axiom.  This is
  the one external hypothesis of the development; everything else is proved.
* §2  Basis exchange for the completions of a prefix atom (a minor of the
  Catalan matroid) — Step 1 of the proof of Proposition `prop:oneside`.
* §3  The fibers `S_s(I)` of Step 3 of that proof, and their identification
  with the per-atom completion fibers.
* §4  Proposition `prop:oneside` and the wiring `CGMContraction → CGMFactorization`.
-/
import Dyckcert.TowardsUpperBound.OrderedDegree
import Dyckcert.UpperBound.UpperAssembly
namespace DyckCert
namespace OneSided

open Finset
open TwoEnded Marginals Cliques

/-! ## §1  Abstract entropy and the CGM contraction statement -/

/-- Entropy of `g` under the uniform measure on a finite set `C`, over an
arbitrary type (the abstract-matroid counterpart of `entOn`). -/
noncomputable def entA {β : Type*} (C : Finset β) (g : β → ℝ) : ℝ :=
  (∑ z ∈ C, g z * Real.log (g z)) / C.card
    - (∑ z ∈ C, g z) / C.card * Real.log ((∑ z ∈ C, g z) / C.card)

/-- On Dyck words, `entA` is `entOn`. -/
lemma entA_eq_entOn (n : ℕ) (C : Finset (DyckWordN n)) (f : DyckWordN n → ℝ) :
    entA C f = entOn n C f := rfl

/-- **The basis-exchange axiom** for a finite family of finite sets. -/
def BasisExchange {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α)) : Prop :=
  ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∀ x ∈ B₁ \ B₂,
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ ℬ

/-- **The Cryan–Guo–Mousa entropy contraction, at abstract-matroid
generality** (paper eq. `eq:cgm`; M. Cryan, H. Guo, G. Mousa, *Modified
log-Sobolev inequalities for strongly log-concave distributions*, Ann.
Probab. 49 (2021) 506–525).

For the uniform measure on the bases `ℬ` of any matroid — presented by its
finite family of bases, i.e. a nonempty equicardinal family satisfying the
exchange axiom — deleting a uniformly random element of a uniformly random
basis contracts entropy: `Ent(g) ≤ r · E_J [Ent(g | completions of J)]`.
Written with the expectation expanded (each pair `(B, e ∈ B)` is equally
likely, and the completions of `J = B \ {e}` are the bases containing `J`),
and multiplied through by `|ℬ|`, this is exactly the statement below.

This is the one external hypothesis of the development; the mixing upper
bounds take it as an explicit argument. -/
def CGMContraction : Prop :=
  ∀ (α : Type) [DecidableEq α] (ℬ : Finset (Finset α)) (r : ℕ),
    ℬ.Nonempty → (∀ B ∈ ℬ, B.card = r) → BasisExchange ℬ →
    ∀ g : Finset α → ℝ, (∀ B, 0 ≤ g B) →
      (ℬ.card : ℝ) * entA ℬ g
        ≤ ∑ B ∈ ℬ, ∑ e ∈ B, entA (ℬ.filter fun B' => B.erase e ⊆ B') g

/-- Lift of `f : DyckWordN n → ℝ` along `upSet` (value `0` off the image). -/
noncomputable def liftF (n : ℕ) (f : DyckWordN n → ℝ) :
    Finset (Fin (2 * n)) → ℝ :=
  fun B => ∑ z ∈ univ.filter (fun z : DyckWordN n => upSet n z = B), f z

lemma liftF_upSet (n : ℕ) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    liftF n f (upSet n x) = f x := by
  unfold liftF
  have h : univ.filter (fun z : DyckWordN n => upSet n z = upSet n x) = {x} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => upSet_injective n h, fun h => by rw [h]⟩
  rw [h, Finset.sum_singleton]

lemma liftF_nonneg (n : ℕ) (f : DyckWordN n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (B : Finset (Fin (2 * n))) : 0 ≤ liftF n f B :=
  Finset.sum_nonneg fun z _ => hf z

lemma sum_image_upSet (n : ℕ) (A : Finset (DyckWordN n))
    (F : Finset (Fin (2 * n)) → ℝ) :
    ∑ B ∈ A.image (upSet n), F B = ∑ z ∈ A, F (upSet n z) :=
  Finset.sum_image fun z₁ _ z₂ _ h => upSet_injective n h

/-- Transport of the entropy along `upSet`. -/
lemma entA_image_upSet (n : ℕ) (A : Finset (DyckWordN n)) (f : DyckWordN n → ℝ) :
    entA (A.image (upSet n)) (liftF n f) = entOn n A f := by
  have hcard : (A.image (upSet n)).card = A.card :=
    Finset.card_image_of_injOn fun z₁ _ z₂ _ h => upSet_injective n h
  have hsum1 : ∑ B ∈ A.image (upSet n), liftF n f B * Real.log (liftF n f B)
      = ∑ z ∈ A, f z * Real.log (f z) := by
    rw [sum_image_upSet]
    exact Finset.sum_congr rfl fun z _ => by rw [liftF_upSet]
  have hsum2 : ∑ B ∈ A.image (upSet n), liftF n f B = ∑ z ∈ A, f z := by
    rw [sum_image_upSet]
    exact Finset.sum_congr rfl fun z _ => liftF_upSet n f z
  unfold entA
  rw [hsum1, hsum2, hcard]
  rfl

/-- `image` and `filter (J ⊆ ·)` commute along `upSet`. -/
lemma image_filter_subset (n : ℕ) (A : Finset (DyckWordN n))
    (J : Finset (Fin (2 * n))) :
    (A.image (upSet n)).filter (fun B => J ⊆ B)
      = (A.filter (fun z => J ⊆ upSet n z)).image (upSet n) := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hJ⟩
    exact ⟨z, ⟨hz, hJ⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hJ⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hJ⟩

/-! ## §2  Basis exchange for the completions of a prefix atom -/

/-- `upRank` as a rank inside the up-step set. -/
lemma upRank_eq_filter (n : ℕ) (z : DyckWordN n) (i : Fin (2 * n)) :
    upRank n z i = ((upSet n z).filter (· ≤ i)).card := by
  unfold upRank
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_upSet]
  tauto

/-- The Catalan condition in rank form, for the up-step set of a Dyck word. -/
lemma catalan_rank (n : ℕ) (z : DyckWordN n) :
    ∀ e ∈ upSet n z, (e : ℕ) + 2 ≤ 2 * ((upSet n z).filter (· ≤ e)).card := by
  intro e he
  rw [mem_upSet] at he
  rw [← upRank_eq_filter]
  exact catalan_bound n z e he

/-- A finset of `n` positions satisfying the rank form of the Catalan
condition is the up-step set of a Dyck word. -/
lemma exists_dyck_of_rank (n : ℕ) (B : Finset (Fin (2 * n)))
    (hcard : B.card = n)
    (hrank : ∀ e ∈ B, (e : ℕ) + 2 ≤ 2 * (B.filter (· ≤ e)).card) :
    ∃ z : DyckWordN n, upSet n z = B := by
  classical
  set w : Fin (2 * n) → Bool := fun i => decide (i ∈ B) with hwdef
  have hwiff : ∀ i, w i = true ↔ i ∈ B := by
    intro i
    rw [hwdef]
    simp
  have hfil : (univ.filter fun i : Fin (2 * n) => w i = true) = B := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact hwiff i
  have hupC : ∀ t : ℕ, upCount n w t
      = (B.filter (fun j : Fin (2 * n) => (j : ℕ) < t)).card := by
    intro t
    unfold upCount
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rw [hwiff j]
    tauto
  have hdyck : IsDyck n w := by
    refine isDyck_of_catalan n w (by rw [hfil]; exact hcard) ?_
    intro i hi
    rw [hupC]
    have hBfil : B.filter (fun j : Fin (2 * n) => (j : ℕ) < (i : ℕ) + 1)
        = B.filter (· ≤ i) := by
      apply Finset.filter_congr
      intro j _
      simp only [Fin.le_def]
      omega
    rw [hBfil]
    exact hrank i ((hwiff i).mp hi)
  exact ⟨⟨w, hdyck⟩, hfil⟩

/-- **Exchange for Catalan rank systems**: if `B₁, B₂` are equicardinal and
both satisfy the rank form of the Catalan condition, then for any
`x ∈ B₁ \ B₂` the minimum of `B₂ \ B₁` can replace `x` inside `B₁`. -/
lemma catalan_exchange_ranks (n : ℕ) {B₁ B₂ : Finset (Fin (2 * n))}
    (hc : B₁.card = B₂.card)
    (h₁ : ∀ e ∈ B₁, (e : ℕ) + 2 ≤ 2 * (B₁.filter (· ≤ e)).card)
    (h₂ : ∀ e ∈ B₂, (e : ℕ) + 2 ≤ 2 * (B₂.filter (· ≤ e)).card)
    {x : Fin (2 * n)} (hx₁ : x ∈ B₁) (hx₂ : x ∉ B₂) :
    ∃ y ∈ B₂ \ B₁, ∀ e ∈ insert y (B₁.erase x),
      (e : ℕ) + 2 ≤ 2 * ((insert y (B₁.erase x)).filter (· ≤ e)).card := by
  classical
  have hne : (B₂ \ B₁).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have heq : B₂ = B₁ := Finset.eq_of_subset_of_card_le hsub hc.le
    rw [heq] at hx₂
    exact hx₂ hx₁
  set y := (B₂ \ B₁).min' hne with hydef
  have hymem := (B₂ \ B₁).min'_mem hne
  have hy₂ : y ∈ B₂ := (Finset.mem_sdiff.mp hymem).1
  have hy₁ : y ∉ B₁ := (Finset.mem_sdiff.mp hymem).2
  have hmin : ∀ a ∈ B₂, (a : ℕ) < (y : ℕ) → a ∈ B₁ := by
    intro a ha hlt
    by_contra hnot
    have hle : y ≤ a := Finset.min'_le _ a (Finset.mem_sdiff.mpr ⟨ha, hnot⟩)
    have hle' : (y : ℕ) ≤ (a : ℕ) := hle
    omega
  refine ⟨y, hymem, ?_⟩
  intro e he
  rcases Finset.mem_insert.mp he with heq | heB
  · have he₂ : e ∈ B₂ := by rw [heq]; exact hy₂
    have heyv : (e : ℕ) = (y : ℕ) := by rw [heq]
    have hsub : B₂.filter (· ≤ e) ⊆ (insert y (B₁.erase x)).filter (· ≤ e) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨?_, ha.2⟩
      rcases eq_or_ne a y with rfl | hay
      · exact Finset.mem_insert_self y _
      · have hvne : (a : ℕ) ≠ (y : ℕ) := fun h => hay (Fin.ext h)
        have hle : (a : ℕ) ≤ (e : ℕ) := ha.2
        have haB₁ : a ∈ B₁ := hmin a ha.1 (by omega)
        have hax : a ≠ x := fun h => hx₂ (h ▸ ha.1)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hax, haB₁⟩)
    have hcard := Finset.card_le_card hsub
    have h₂e := h₂ e he₂
    omega
  · obtain ⟨hex, heB₁⟩ := Finset.mem_erase.mp heB
    have h₁e := h₁ e heB₁
    by_cases hye : (y : ℕ) ≤ (e : ℕ)
    · by_cases hxe : (x : ℕ) ≤ (e : ℕ)
      · have hyeF : y ≤ e := hye
        have hxfil : x ∈ B₁.filter (· ≤ e) :=
          Finset.mem_filter.mpr ⟨hx₁, hxe⟩
        have hcard' : ((insert y (B₁.erase x)).filter (· ≤ e)).card
            = (B₁.filter (· ≤ e)).card := by
          rw [Finset.filter_insert, if_pos hyeF,
            Finset.filter_erase,
            Finset.card_insert_of_notMem
              (fun hmem =>
                hy₁ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).1),
            Finset.card_erase_of_mem hxfil]
          have hpos : 1 ≤ (B₁.filter (· ≤ e)).card :=
            Finset.card_pos.mpr ⟨x, hxfil⟩
          omega
        omega
      · have hsub : B₁.filter (· ≤ e) ⊆ (insert y (B₁.erase x)).filter (· ≤ e) := by
          intro a ha
          rw [Finset.mem_filter] at ha ⊢
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ha.1⟩), ha.2⟩
          intro hax
          rw [hax] at ha
          exact hxe ha.2
        have hcard' := Finset.card_le_card hsub
        omega
    · by_cases hxe : (x : ℕ) ≤ (e : ℕ)
      · -- x ≤ e < y : the interesting case
        have hvne : (e : ℕ) ≠ (x : ℕ) := fun h => hex (Fin.ext h)
        have hxfil : x ∈ B₁.filter (· ≤ e) := Finset.mem_filter.mpr ⟨hx₁, hxe⟩
        have hyeF : ¬ (y ≤ e) := fun h => hye h
        have hfe : (insert y (B₁.erase x)).filter (· ≤ e)
            = (B₁.filter (· ≤ e)).erase x := by
          rw [Finset.filter_insert, if_neg hyeF, Finset.filter_erase]
        have hcarde : ((insert y (B₁.erase x)).filter (· ≤ e)).card
            = (B₁.filter (· ≤ e)).card - 1 := by
          rw [hfe, Finset.card_erase_of_mem hxfil]
        have hr₁pos : 1 ≤ (B₁.filter (· ≤ e)).card := Finset.card_pos.mpr ⟨x, hxfil⟩
        by_cases heB₂ : e ∈ B₂
        · have hsub : B₂.filter (· ≤ e) ⊆ (B₁.filter (· ≤ e)).erase x := by
            intro a ha
            rw [Finset.mem_filter] at ha
            have hae : (a : ℕ) ≤ (e : ℕ) := ha.2
            refine Finset.mem_erase.mpr ⟨fun h => hx₂ (h ▸ ha.1),
              Finset.mem_filter.mpr ⟨hmin a ha.1 (by omega), ha.2⟩⟩
          have hc2 := Finset.card_le_card hsub
          have herase : ((B₁.filter (· ≤ e)).erase x).card
              = (B₁.filter (· ≤ e)).card - 1 := Finset.card_erase_of_mem hxfil
          have h₂e := h₂ e heB₂
          omega
        · have hsub : B₂.filter (· ≤ e) ⊆ ((B₁.filter (· ≤ e)).erase x).erase e := by
            intro a ha
            rw [Finset.mem_filter] at ha
            have hae : (a : ℕ) ≤ (e : ℕ) := ha.2
            refine Finset.mem_erase.mpr ⟨fun h => heB₂ (h ▸ ha.1),
              Finset.mem_erase.mpr ⟨fun h => hx₂ (h ▸ ha.1),
                Finset.mem_filter.mpr ⟨hmin a ha.1 (by omega), ha.2⟩⟩⟩
          have hefil : e ∈ (B₁.filter (· ≤ e)).erase x :=
            Finset.mem_erase.mpr ⟨hex, Finset.mem_filter.mpr ⟨heB₁, le_refl e⟩⟩
          have hc2 : (B₂.filter (· ≤ e)).card + 2 ≤ (B₁.filter (· ≤ e)).card := by
            have hcc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hefil, Finset.card_erase_of_mem hxfil] at hcc
            have hpos2 : 1 ≤ ((B₁.filter (· ≤ e)).erase x).card :=
              Finset.card_pos.mpr ⟨e, hefil⟩
            have herase : ((B₁.filter (· ≤ e)).erase x).card
                = (B₁.filter (· ≤ e)).card - 1 := Finset.card_erase_of_mem hxfil
            omega
          have hB₁pos : 1 ≤ B₁.card := Finset.card_pos.mpr ⟨x, hx₁⟩
          have hne2 : (B₂.filter (fun a : Fin (2 * n) => (e : ℕ) < (a : ℕ))).Nonempty := by
            by_contra hnone
            rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hnone
            have hall : B₂.filter (· ≤ e) = B₂ := by
              apply Finset.filter_true_of_mem
              intro a ha
              have hna := hnone ha
              show (a : ℕ) ≤ (e : ℕ)
              omega
            have hfl : (B₁.filter (· ≤ e)).card ≤ B₁.card := Finset.card_filter_le _ _
            rw [hall] at hc2
            omega
          set a := (B₂.filter (fun a : Fin (2 * n) => (e : ℕ) < (a : ℕ))).min' hne2
            with hadef
          have hamem := (B₂.filter (fun a : Fin (2 * n) => (e : ℕ) < (a : ℕ))).min'_mem hne2
          rw [Finset.mem_filter] at hamem
          have hsub3 : B₂.filter (· ≤ a) ⊆ insert a (B₂.filter (· ≤ e)) := by
            intro c hc'
            rw [Finset.mem_filter] at hc'
            rcases eq_or_ne c a with rfl | hca
            · exact Finset.mem_insert_self a _
            · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc'.1, ?_⟩)
              by_contra hce
              have hce' : (e : ℕ) < (c : ℕ) := by
                have : ¬ ((c : ℕ) ≤ (e : ℕ)) := hce
                omega
              have hcm : c ∈ B₂.filter (fun a : Fin (2 * n) => (e : ℕ) < (a : ℕ)) :=
                Finset.mem_filter.mpr ⟨hc'.1, hce'⟩
              have hac : a ≤ c := Finset.min'_le _ c hcm
              have hac' : (a : ℕ) ≤ (c : ℕ) := hac
              have hca' : (c : ℕ) ≤ (a : ℕ) := hc'.2
              exact hca (Fin.ext (by omega))
          have hc3 : (B₂.filter (· ≤ a)).card ≤ (B₂.filter (· ≤ e)).card + 1 :=
            le_trans (Finset.card_le_card hsub3) (Finset.card_insert_le _ _)
          have h₂a := h₂ a hamem.1
          have hea : (e : ℕ) < (a : ℕ) := hamem.2
          omega
      · have hsub : B₁.filter (· ≤ e) ⊆ (insert y (B₁.erase x)).filter (· ≤ e) := by
          intro a ha
          rw [Finset.mem_filter] at ha ⊢
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ha.1⟩), ha.2⟩
          intro hax
          rw [hax] at ha
          exact hxe ha.2
        have hcard' := Finset.card_le_card hsub
        omega

/-- Two words of one prefix atom agree below the prefix length. -/
lemma atom_agree (n s : ℕ) (hs : s ≤ n) {z₁ z₂ : DyckWordN n}
    (h : prefixKey n s z₁ = prefixKey n s z₂) :
    ∀ i : Fin (2 * n), (i : ℕ) < prefLen n s z₁.1 → z₂.1 i = z₁.1 i := by
  intro i hi
  have h' := (prefixKey_eq_iff n s z₁ z₂ hs).mp h.symm
  exact (take_ofFn_eq_iff n _ z₂.1 z₁.1 (prefLen_le_length n s z₁ hs)).mp h' i hi

/-- Positions where two words of one atom differ lie beyond the prefix. -/
lemma atom_sdiff_ge (n s : ℕ) (hs : s ≤ n) {z₁ z₂ : DyckWordN n}
    (h : prefixKey n s z₁ = prefixKey n s z₂) {p : Fin (2 * n)}
    (hp₁ : p ∈ upSet n z₁) (hp₂ : p ∉ upSet n z₂) :
    prefLen n s z₁.1 ≤ (p : ℕ) := by
  by_contra hcon
  push_neg at hcon
  have hag := atom_agree n s hs h p hcon
  rw [mem_upSet] at hp₁ hp₂
  rw [hag] at hp₂
  exact hp₂ hp₁

/-- **Basis exchange for the completions of a prefix atom** (Step 1 of the
proof of Proposition `prop:oneside`): the up-step sets of the words of one
`prefixKey` atom are the bases of a minor of the Catalan matroid, so they
satisfy the exchange axiom. -/
theorem exchange_atom (n s : ℕ) (hs : s ≤ n) (x₀ : DyckWordN n) :
    BasisExchange ((univ.filter fun z : DyckWordN n =>
      prefixKey n s z = prefixKey n s x₀).image (upSet n)) := by
  intro B₁ hB₁ B₂ hB₂ x hx
  obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hB₁
  obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hB₂
  rw [mem_filter] at hz₁ hz₂
  rw [Finset.mem_sdiff] at hx
  obtain ⟨y, hymem, hrank'⟩ := catalan_exchange_ranks n
    (by rw [card_upSet, card_upSet]) (catalan_rank n z₁) (catalan_rank n z₂)
    hx.1 hx.2
  have hy₂ : y ∈ upSet n z₂ := (Finset.mem_sdiff.mp hymem).1
  have hy₁ : y ∉ upSet n z₁ := (Finset.mem_sdiff.mp hymem).2
  have hn : 1 ≤ n := by
    have hpos := Finset.card_pos.mpr ⟨x, hx.1⟩
    rwa [card_upSet] at hpos
  have hcard' : (insert y ((upSet n z₁).erase x)).card = n := by
    rw [Finset.card_insert_of_notMem
        (fun hmem => hy₁ (Finset.mem_of_mem_erase hmem)),
      Finset.card_erase_of_mem hx.1, card_upSet]
    omega
  obtain ⟨z', hz'⟩ := exists_dyck_of_rank n _ hcard' hrank'
  have hpk12 : prefixKey n s z₁ = prefixKey n s z₂ := hz₁.2.trans hz₂.2.symm
  have hLx : prefLen n s z₁.1 ≤ (x : ℕ) := atom_sdiff_ge n s hs hpk12 hx.1 hx.2
  have hLeq : prefLen n s z₂.1 = prefLen n s z₁.1 :=
    prefLen_eq_of_prefixKey_eq n s z₂ z₁ hs hpk12.symm
  have hLy' : prefLen n s z₂.1 ≤ (y : ℕ) :=
    atom_sdiff_ge n s hs hpk12.symm hy₂ hy₁
  have hLy : prefLen n s z₁.1 ≤ (y : ℕ) := by omega
  have hagree : ∀ i : Fin (2 * n), (i : ℕ) < prefLen n s z₁.1 →
      z'.1 i = z₁.1 i := by
    intro i hi
    have hix : i ≠ x := fun h => by rw [h] at hi; omega
    have hiy : i ≠ y := fun h => by rw [h] at hi; omega
    have hmem : z'.1 i = true ↔ z₁.1 i = true := by
      rw [← mem_upSet, ← mem_upSet, hz', Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact absurd h hiy
        · exact h
      · intro h
        exact Or.inr ⟨hix, h⟩
    cases h1 : z'.1 i <;> cases h2 : z₁.1 i <;> simp_all
  have hpk : prefixKey n s z' = prefixKey n s x₀ := by
    have htake : prefixKey n s z' = prefixKey n s z₁ :=
      (prefixKey_eq_iff n s z₁ z' hs).mpr
        ((take_ofFn_eq_iff n _ z'.1 z₁.1 (prefLen_le_length n s z₁ hs)).mpr hagree)
    rw [htake, hz₁.2]
  refine ⟨y, hymem, ?_⟩
  rw [Finset.mem_image]
  exact ⟨z', mem_filter.mpr ⟨mem_univ z', hpk⟩, hz'⟩

/-! ## §3  The fibers `S_s(I)` and their atom identification -/

/-- Rank computation in a set of the form `insert p I`. -/
lemma upRank_insert (n : ℕ) (z : DyckWordN n) (I : Finset (Fin (2 * n)))
    (p : Fin (2 * n)) (hp : p ∉ I) (hup : upSet n z = insert p I)
    (i : Fin (2 * n)) :
    upRank n z i = (I.filter (· ≤ i)).card + if p ≤ i then 1 else 0 := by
  rw [upRank_eq_filter, hup, Finset.filter_insert]
  by_cases hpi : p ≤ i
  · rw [if_pos hpi, if_pos hpi, Finset.card_insert_of_notMem
      (fun hmem => hp (Finset.mem_of_mem_filter p hmem))]
  · rw [if_neg hpi, if_neg hpi, add_zero]

/-- The rank set strictly grows across a member above `p`. -/
lemma filter_le_card_lt (n : ℕ) (I : Finset (Fin (2 * n))) {p i : Fin (2 * n)}
    (hpi : (p : ℕ) < (i : ℕ)) (hi : i ∈ I) :
    (I.filter (· ≤ p)).card + 1 ≤ (I.filter (· ≤ i)).card := by
  have hsub : insert i (I.filter (· ≤ p)) ⊆ I.filter (· ≤ i) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haf
    · exact Finset.mem_filter.mpr ⟨hi, le_refl a⟩
    · rw [Finset.mem_filter] at haf ⊢
      have h1 : (a : ℕ) ≤ (p : ℕ) := haf.2
      exact ⟨haf.1, show (a : ℕ) ≤ (i : ℕ) by omega⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem
    (fun hmem => by
      have h1 : (i : ℕ) ≤ (p : ℕ) := (Finset.mem_filter.mp hmem).2
      omega)] at hcard

/-- **The atom of a late completion depends only on the facet** (Step 3 of
the proof of Proposition `prop:oneside`): if the extra element of a completion
of `I` has rank `> s`, the prefix atom of the completion is determined by `I`
alone. -/
lemma prefixKey_of_late_extra (n s : ℕ) {I : Finset (Fin (2 * n))}
    {z : DyckWordN n} {p : Fin (2 * n)} (hp : p ∉ I)
    (hup : upSet n z = insert p I) (hlate : s < upRank n z p) :
    prefixKey n s z = I.filter (fun i => (I.filter (· ≤ i)).card ≤ s) := by
  have hrk := upRank_insert n z I p hp hup
  have hrkp : (I.filter (· ≤ p)).card + 1 = upRank n z p := by
    rw [hrk p, if_pos (le_refl p)]
  ext i
  simp only [prefixKey, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hzi, hle⟩
    have hiI : i = p ∨ i ∈ I := by
      have hm : i ∈ upSet n z := (mem_upSet n z i).mpr hzi
      rw [hup] at hm
      exact Finset.mem_insert.mp hm
    rcases hiI with rfl | hiI
    · omega
    · refine ⟨hiI, ?_⟩
      rw [hrk i] at hle
      by_cases hpi : p ≤ i
      · have hpiv : (p : ℕ) < (i : ℕ) := by
          have h1 : (p : ℕ) ≤ (i : ℕ) := hpi
          have h2 : (p : ℕ) ≠ (i : ℕ) := fun h => hp (by
            rw [show p = i from Fin.ext h]
            exact hiI)
          omega
        have hgrow := filter_le_card_lt n I hpiv hiI
        rw [if_pos hpi] at hle
        omega
      · rw [if_neg hpi, add_zero] at hle
        exact hle
  · rintro ⟨hiI, hcard⟩
    have hzi : z.1 i = true := by
      have hm : i ∈ upSet n z := by
        rw [hup]
        exact Finset.mem_insert_of_mem hiI
      rwa [mem_upSet] at hm
    refine ⟨hzi, ?_⟩
    rw [hrk i]
    by_cases hpi : p ≤ i
    · have hpiv : (p : ℕ) < (i : ℕ) := by
        have h1 : (p : ℕ) ≤ (i : ℕ) := hpi
        have h2 : (p : ℕ) ≠ (i : ℕ) := fun h => hp (by
          rw [show p = i from Fin.ext h]
          exact hiI)
        omega
      have hgrow := filter_le_card_lt n I hpiv hiI
      omega
    · rw [if_neg hpi, add_zero]
      exact hcard

/-- The fiber `S_s(I)` of Step 3 of the proof of Proposition `prop:oneside`:
completions of `I` whose extra element has rank `> s`. -/
def Ssub (n s : ℕ) (I : Finset (Fin (2 * n))) : Finset (DyckWordN n) :=
  (clique n I).filter (fun z => ∀ p ∈ upSet n z, p ∉ I → s < upRank n z p)

/-- **Step 3, fiber identification**: deleting an up-step of rank `> s` from
`x` leaves, inside the atom of `x`, exactly the fiber `S_s(I)` — a set that
depends on the facet `I` alone. -/
lemma atom_fiber_eq_Ssub (n s : ℕ) (hn : 1 ≤ n) (x : DyckWordN n)
    (e : Fin (2 * n)) (he : x.1 e = true) (hlate : s < upRank n x e) :
    univ.filter (fun z : DyckWordN n => prefixKey n s z = prefixKey n s x ∧
        (upSet n x).erase e ⊆ upSet n z)
      = Ssub n s ((upSet n x).erase e) := by
  have heup : e ∈ upSet n x := (mem_upSet n x e).mpr he
  have hIcard : ((upSet n x).erase e).card = n - 1 := by
    rw [Finset.card_erase_of_mem heup, card_upSet]
  have hxext : upSet n x = insert e ((upSet n x).erase e) :=
    (Finset.insert_erase heup).symm
  have heI : e ∉ (upSet n x).erase e := Finset.notMem_erase e _
  ext z
  simp only [mem_filter, mem_univ, true_and, Ssub, mem_clique]
  constructor
  · rintro ⟨hpk, hsub⟩
    refine ⟨hsub, ?_⟩
    intro p hpz hpI
    by_contra hcon
    push_neg at hcon
    have hppk : p ∈ prefixKey n s z := by
      simp only [prefixKey, mem_filter, mem_univ, true_and]
      exact ⟨(mem_upSet n z p).mp hpz, hcon⟩
    rw [hpk] at hppk
    simp only [prefixKey, mem_filter, mem_univ, true_and] at hppk
    have hpe : p ≠ e := fun h => by
      rw [h] at hppk
      have h2 := hppk.2
      omega
    exact hpI (Finset.mem_erase.mpr ⟨hpe, (mem_upSet n x p).mpr hppk.1⟩)
  · rintro ⟨hsub, hextra⟩
    refine ⟨?_, hsub⟩
    obtain ⟨a, haI, haup⟩ := exists_insert_of_mem_clique n hIcard hn
      ((mem_clique n _ z).mpr hsub)
    have haz : a ∈ upSet n z := by
      rw [haup]
      exact Finset.mem_insert_self a _
    have hlatez : s < upRank n z a := hextra a haz haI
    rw [prefixKey_of_late_extra n s haI haup hlatez,
      prefixKey_of_late_extra n s heI hxext hlate]

/-- Deleting a prefix up-step (rank `≤ s`) leaves a singleton fiber. -/
lemma atom_fiber_eq_singleton (n s : ℕ) (x : DyckWordN n)
    (e : Fin (2 * n)) (he : x.1 e = true) (hearly : upRank n x e ≤ s) :
    univ.filter (fun z : DyckWordN n => prefixKey n s z = prefixKey n s x ∧
        (upSet n x).erase e ⊆ upSet n z) = {x} := by
  ext z
  simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hpk, hsub⟩
    have hepk : e ∈ prefixKey n s x := by
      simp only [prefixKey, mem_filter, mem_univ, true_and]
      exact ⟨he, hearly⟩
    rw [← hpk] at hepk
    simp only [prefixKey, mem_filter, mem_univ, true_and] at hepk
    have hez : e ∈ upSet n z := (mem_upSet n z e).mpr hepk.1
    have hsub2 : upSet n x ⊆ upSet n z := by
      intro q hq
      rcases eq_or_ne q e with rfl | hqe
      · exact hez
      · exact hsub (Finset.mem_erase.mpr ⟨hqe, hq⟩)
    have hequ : upSet n x = upSet n z :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [card_upSet, card_upSet])
    exact (upSet_injective n hequ).symm
  · rintro rfl
    exact ⟨rfl, fun q hq => Finset.mem_of_mem_erase hq⟩

/-! ## §4  Proposition `prop:oneside` and the wiring -/

/-- The conditional entropy, scaled by `|D_n|`. -/
lemma entCond_scaled (n : ℕ) {κ : Type*} [DecidableEq κ]
    (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) :
    (Fintype.card (DyckWordN n) : ℝ) * entCond n key f
      = ∑ k ∈ univ.image key,
          ((univ.filter fun x => key x = k).card : ℝ)
            * entOn n (univ.filter fun x => key x = k) f := by
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    have hpos : 0 < Fintype.card (DyckWordN n) :=
      Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
    exact_mod_cast hpos
  unfold entCond
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- **Step 2 of the proof of Proposition `prop:oneside`** (eq. `eq:atomineq`):
the CGM contraction applied to the minor left by conditioning on one prefix
atom. -/
lemma atom_cgm (hCGM : CGMContraction) (n s : ℕ) (hs : s ≤ n)
    (x₀ : DyckWordN n) (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    ((univ.filter fun z : DyckWordN n =>
        prefixKey n s z = prefixKey n s x₀).card : ℝ)
        * entOn n (univ.filter fun z : DyckWordN n =>
            prefixKey n s z = prefixKey n s x₀) f
      ≤ ∑ x ∈ univ.filter (fun z : DyckWordN n =>
            prefixKey n s z = prefixKey n s x₀),
          ∑ e ∈ upSet n x, entOn n (univ.filter (fun z : DyckWordN n =>
            prefixKey n s z = prefixKey n s x₀ ∧
              (upSet n x).erase e ⊆ upSet n z)) f := by
  classical
  set A := univ.filter (fun z : DyckWordN n =>
    prefixKey n s z = prefixKey n s x₀) with hAdef
  have hAne : A.Nonempty := ⟨x₀, by rw [hAdef]; simp⟩
  have hcgm := hCGM (Fin (2 * n)) (A.image (upSet n)) n
    (hAne.image _)
    (fun B hB => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hB
      exact card_upSet n z)
    (exchange_atom n s hs x₀)
    (liftF n f) (liftF_nonneg n f (fun x => (hf x).le))
  rw [Finset.card_image_of_injOn (fun z₁ _ z₂ _ h => upSet_injective n h),
    entA_image_upSet] at hcgm
  refine le_trans hcgm (le_of_eq ?_)
  rw [sum_image_upSet]
  refine Finset.sum_congr rfl fun x hx => ?_
  refine Finset.sum_congr rfl fun e he => ?_
  rw [image_filter_subset, entA_image_upSet]
  congr 1
  rw [hAdef, Finset.filter_filter]

/-- **The per-atom sum, reduced to the tail deletions**: prefix deletions
leave singleton fibers of zero entropy, tail deletions leave the `S_s(I)`. -/
lemma atom_tail_bound (hCGM : CGMContraction) (n s : ℕ) (hn : 1 ≤ n)
    (hs : s ≤ n) (x₀ : DyckWordN n) (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    ((univ.filter fun z : DyckWordN n =>
        prefixKey n s z = prefixKey n s x₀).card : ℝ)
        * entOn n (univ.filter fun z : DyckWordN n =>
            prefixKey n s z = prefixKey n s x₀) f
      ≤ ∑ x ∈ univ.filter (fun z : DyckWordN n =>
            prefixKey n s z = prefixKey n s x₀),
          ∑ e ∈ (upSet n x).filter (fun e => s < upRank n x e),
            entOn n (Ssub n s ((upSet n x).erase e)) f := by
  refine le_trans (atom_cgm hCGM n s hs x₀ f hf) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_filter] at hx
  have hpk : ∀ J : Finset (Fin (2 * n)),
      univ.filter (fun z : DyckWordN n =>
        prefixKey n s z = prefixKey n s x₀ ∧ J ⊆ upSet n z)
      = univ.filter (fun z : DyckWordN n =>
        prefixKey n s z = prefixKey n s x ∧ J ⊆ upSet n z) := by
    intro J
    apply Finset.filter_congr
    intro z _
    rw [hx.2]
  rw [← Finset.sum_filter_add_sum_filter_not (upSet n x)
    (fun e => s < upRank n x e)]
  have hzero : ∑ e ∈ (upSet n x).filter (fun e => ¬ s < upRank n x e),
      entOn n (univ.filter (fun z : DyckWordN n =>
        prefixKey n s z = prefixKey n s x₀ ∧
          (upSet n x).erase e ⊆ upSet n z)) f = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    rw [mem_filter] at he
    have hee := (mem_upSet n x e).mp he.1
    have hearly : upRank n x e ≤ s := by
      have h2 := he.2
      omega
    rw [hpk, atom_fiber_eq_singleton n s x e hee hearly, entOn_singleton]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [mem_filter] at he
  have hee := (mem_upSet n x e).mp he.1
  rw [hpk, atom_fiber_eq_Ssub n s hn x e hee he.2]

/-- **Reindexing tail deletions of one word by facets**: the map
`e ↦ (upSet x).erase e` is a bijection from the tail up-steps of `x` onto
the facets whose fiber `S_s(I)` contains `x`. -/
lemma tail_reindex (n s : ℕ) (hn : 1 ≤ n) (x : DyckWordN n)
    (f : DyckWordN n → ℝ) :
    ∑ e ∈ (upSet n x).filter (fun e => s < upRank n x e),
        entOn n (Ssub n s ((upSet n x).erase e)) f
      = ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
          if x ∈ Ssub n s I then entOn n (Ssub n s I) f else 0 := by
  rw [← Finset.sum_filter]
  have hset : ((univ : Finset (Fin (2 * n))).powersetCard (n - 1)).filter
        (fun I => x ∈ Ssub n s I)
      = ((upSet n x).filter (fun e => s < upRank n x e)).image
          (fun e => (upSet n x).erase e) := by
    ext I
    simp only [mem_filter, Finset.mem_powersetCard, Finset.mem_image,
      subset_univ, true_and]
    constructor
    · rintro ⟨hIcard, hIx⟩
      have hclique : x ∈ clique n I := (Finset.mem_filter.mp hIx).1
      obtain ⟨a, haI, haup⟩ := exists_insert_of_mem_clique n hIcard hn hclique
      have hax : a ∈ upSet n x := by
        rw [haup]
        exact Finset.mem_insert_self a _
      have hrank : s < upRank n x a := (Finset.mem_filter.mp hIx).2 a hax haI
      refine ⟨a, ⟨hax, hrank⟩, ?_⟩
      rw [haup, Finset.erase_insert haI]
    · rintro ⟨e, he, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.card_erase_of_mem he.1, card_upSet]
      · rw [Ssub, Finset.mem_filter]
        refine ⟨(mem_clique n _ x).mpr
          (fun q hq => Finset.mem_of_mem_erase hq), ?_⟩
        intro p hpx hpI
        have hpe : p = e := by
          by_contra hne
          exact hpI (Finset.mem_erase.mpr ⟨hne, hpx⟩)
        rw [hpe]
        exact he.2
  have hinj : ∀ e₁ ∈ (upSet n x).filter (fun e => s < upRank n x e),
      ∀ e₂ ∈ (upSet n x).filter (fun e => s < upRank n x e),
      (upSet n x).erase e₁ = (upSet n x).erase e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_filter] at he₁ he₂
    by_contra hne
    have hmem : e₁ ∈ (upSet n x).erase e₂ := Finset.mem_erase.mpr ⟨hne, he₁.1⟩
    rw [← heq] at hmem
    exact (Finset.notMem_erase e₁ _) hmem
  rw [hset, Finset.sum_image hinj]

/-- **Paper eq. `eq:reindexed`**: the level-`s` residual entropy, scaled by
`|D_n|`, is at most `∑_I |S_s(I)| · Ent_{S_s(I)}(f)`. -/
lemma level_bound (hCGM : CGMContraction) (n s : ℕ) (hn : 1 ≤ n) (hs : s ≤ n)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    (Fintype.card (DyckWordN n) : ℝ) * entCond n (prefixKey n s) f
      ≤ ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
          ((Ssub n s I).card : ℝ) * entOn n (Ssub n s I) f := by
  classical
  rw [entCond_scaled]
  have hstep1 : ∑ k ∈ univ.image (prefixKey n s),
      ((univ.filter fun x => prefixKey n s x = k).card : ℝ)
        * entOn n (univ.filter fun x => prefixKey n s x = k) f
      ≤ ∑ k ∈ univ.image (prefixKey n s),
          ∑ x ∈ univ.filter (fun z : DyckWordN n => prefixKey n s z = k),
            ∑ e ∈ (upSet n x).filter (fun e => s < upRank n x e),
              entOn n (Ssub n s ((upSet n x).erase e)) f := by
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hk
    exact atom_tail_bound hCGM n s hn hs x₀ f hf
  refine le_trans hstep1 (le_of_eq ?_)
  rw [← UpperAssembly.sum_by_key' n (prefixKey n s)
    (fun x => ∑ e ∈ (upSet n x).filter (fun e => s < upRank n x e),
      entOn n (Ssub n s ((upSet n x).erase e)) f)]
  rw [Finset.sum_congr rfl fun x _ => tail_reindex n s hn x f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **Paper eq. `eq:dsquared`**: by the ordered-degree lemma a clique of
degree `d` is charged at most `d` prefix levels, each at cost at most
`d · Ent_{C_I}(f)`. -/
lemma facet_levels (n : ℕ) (hn : 1 ≤ n) (I : Finset (Fin (2 * n)))
    (hI : I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1))
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    ∑ s ∈ Finset.range n, ((Ssub n s I).card : ℝ) * entOn n (Ssub n s I) f
      ≤ (cdeg n I : ℝ) ^ 2 * entOn n (clique n I) f := by
  rw [Finset.mem_powersetCard] at hI
  have hvanish : ∀ s : ℕ, cdeg n I ≤ s → Ssub n s I = ∅ := by
    intro s hcs
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [Ssub, Finset.mem_filter] at hz
    obtain ⟨a, haI, haup⟩ := exists_insert_of_mem_clique n hI.2 hn hz.1
    have haz : a ∈ upSet n z := by
      rw [haup]
      exact Finset.mem_insert_self a _
    have hrank := hz.2 a haz haI
    have hazb : z.1 a = true := (mem_upSet n z a).mp haz
    have hod := ordered_degree n z a hazb
    have hIeq : (upSet n z).erase a = I := by rw [haup, Finset.erase_insert haI]
    rw [hIeq] at hod
    omega
  have hterm : ∀ s ∈ Finset.range n,
      ((Ssub n s I).card : ℝ) * entOn n (Ssub n s I) f
        ≤ (cdeg n I : ℝ) * entOn n (clique n I) f := fun s _ =>
    entOn_subset n (Ssub n s I) (clique n I) (Finset.filter_subset _ _) f
      (fun x => (hf x).le)
  have hcard : (((Finset.range n).filter (fun s => s < cdeg n I)).card : ℝ)
      ≤ (cdeg n I : ℝ) := by
    have hsub2 : (Finset.range n).filter (fun s => s < cdeg n I)
        ⊆ Finset.range (cdeg n I) := by
      intro s hsm
      rw [Finset.mem_filter] at hsm
      rw [Finset.mem_range]
      exact hsm.2
    have hcc := Finset.card_le_card hsub2
    rw [Finset.card_range] at hcc
    exact_mod_cast hcc
  have hent : 0 ≤ (cdeg n I : ℝ) * entOn n (clique n I) f :=
    mul_nonneg (Nat.cast_nonneg _)
      (Cliques.entOn_nonneg n (clique n I) f (fun x => (hf x).le))
  calc ∑ s ∈ Finset.range n, ((Ssub n s I).card : ℝ) * entOn n (Ssub n s I) f
      = ∑ s ∈ (Finset.range n).filter (fun s => s < cdeg n I),
          ((Ssub n s I).card : ℝ) * entOn n (Ssub n s I) f := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro s hsr hns
        rw [Finset.mem_filter] at hns
        have hcs : cdeg n I ≤ s := by
          rcases Nat.lt_or_ge s (cdeg n I) with h | h
          · exact absurd ⟨hsr, h⟩ hns
          · exact h
        rw [hvanish s hcs]
        simp
    _ ≤ ∑ s ∈ (Finset.range n).filter (fun s => s < cdeg n I),
          (cdeg n I : ℝ) * entOn n (clique n I) f :=
        Finset.sum_le_sum fun s hsm =>
          hterm s (Finset.mem_of_mem_filter s hsm)
    _ = (((Finset.range n).filter (fun s => s < cdeg n I)).card : ℝ)
          * ((cdeg n I : ℝ) * entOn n (clique n I) f) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (cdeg n I : ℝ) * ((cdeg n I : ℝ) * entOn n (clique n I) f) :=
        mul_le_mul_of_nonneg_right hcard hent
    _ = (cdeg n I : ℝ) ^ 2 * entOn n (clique n I) f := by ring

/-- **Proposition `prop:oneside` (one-sided entropy factorization)** from the abstract
CGM entropy contraction, for `1 ≤ n`:
`∑_{s<n} R^U_s(f) ≤ D_n(f)`. -/
theorem oneSided_of_cgm (hCGM : CGMContraction) (n : ℕ) (hn : 1 ≤ n)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    ∑ s ∈ Finset.range n, entCond n (prefixKey n s) f ≤ diss n f := by
  classical
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    have hpos : 0 < Fintype.card (DyckWordN n) :=
      Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
    exact_mod_cast hpos
  refine le_of_mul_le_mul_left ?_ hM
  calc (Fintype.card (DyckWordN n) : ℝ)
        * ∑ s ∈ Finset.range n, entCond n (prefixKey n s) f
      = ∑ s ∈ Finset.range n,
          (Fintype.card (DyckWordN n) : ℝ) * entCond n (prefixKey n s) f :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ s ∈ Finset.range n,
          ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
            ((Ssub n s I).card : ℝ) * entOn n (Ssub n s I) f :=
        Finset.sum_le_sum fun s hs => level_bound hCGM n s hn
          (le_of_lt (Finset.mem_range.mp hs)) f hf
    _ = ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
          ∑ s ∈ Finset.range n,
            ((Ssub n s I).card : ℝ) * entOn n (Ssub n s I) f :=
        Finset.sum_comm
    _ ≤ ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
          (cdeg n I : ℝ) ^ 2 * entOn n (clique n I) f :=
        Finset.sum_le_sum fun I hI => facet_levels n hn I hI f hf
    _ ≤ (Fintype.card (DyckWordN n) : ℝ) * diss n f := facet_budget n hn f hf

/-- **The wiring**: the Cryan–Guo–Mousa entropy contraction at
abstract-matroid generality implies `UpperAssembly.CGMFactorization`, the
one-sided prefix factorization of paper Proposition `prop:oneside`, in the form
used by `UpperAssembly.defective_MLSI_of` and
`SectionTwelveAssembly.mixing_upper_of_gap`. -/
theorem cgmFactorization_of_abstract (hCGM : CGMContraction) :
    UpperAssembly.CGMFactorization := by
  intro n f hf
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.range_zero, Finset.sum_empty]
    exact UpperAssembly.diss_nonneg 0 f hf
  · exact oneSided_of_cgm hCGM n hn f hf

end OneSided
end DyckCert
