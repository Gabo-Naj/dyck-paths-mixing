/-
Paper §`sec:cliques` ("Two entropy inequalities"), in the generality the paper
states them:

* `lem:clique`, eq. (cliquediss): for ANY finite set `C` and `f > 0` on `C`,
  `∑_{{x,y} ⊂ C} Ψ(f x, f y) ≥ |C|² Ent_{Unif(C)}(f)`;
* `lem:subset`, eq. (subset): for `S ⊆ C` finite and `g ≥ 0` on `C`,
  `|S| Ent_{Unif(S)}(g) ≤ |C| Ent_{Unif(C)}(g)`.

The ambient type is arbitrary, and positivity / nonnegativity is assumed only on
the relevant finite set (unlike `DyckCert.clique_dissipation` and
`DyckCert.entOn_subset` in `Dyckcert/Setup/Toolkit.lean`, which are stated on
Dyck words with a global hypothesis). The sum in (cliquediss) runs over the
unordered pairs `{x,y} ⊂ C`, `x ≠ y`, i.e. over the non-diagonal elements of
`C.sym2`.

Convention: `0 log 0 = 0`, which is Lean's `0 * Real.log 0 = 0`.
-/
import Dyckcert.Setup.Toolkit
namespace DyckCert
namespace EntropyLemmas

open Finset

variable {α : Type*}

/-! ## Uniform averages and entropy on an arbitrary finite set -/

/-- `E_{Unif(C)} f` (junk value `0` for `C = ∅`). -/
noncomputable def avgU (C : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ C, f x) / C.card

/-- `Ent_{Unif(C)}(f) = E[f log f] − E f · log E f` (paper §`sec:intro`, Notation). -/
noncomputable def entU (C : Finset α) (f : α → ℝ) : ℝ :=
  avgU C (fun x => f x * Real.log (f x)) - avgU C f * Real.log (avgU C f)

/-- On Dyck words, `entU` is the project's `entOn`. -/
theorem entU_eq_entOn (n : ℕ) (C : Finset (DyckWordN n)) (f : DyckWordN n → ℝ) :
    entU C f = entOn n C f := rfl

lemma psi_comm (a b : ℝ) : psi a b = psi b a := by
  simp only [psi]; ring

lemma psi_self (a : ℝ) : psi a a = 0 := by
  simp [psi]

/-- `Ψ(f x, f y)` as a function of the unordered pair `{x,y}`. -/
noncomputable def psiPair (f : α → ℝ) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun x y => psi (f x) (f y), fun x y => psi_comm (f x) (f y)⟩

@[simp] lemma psiPair_mk (f : α → ℝ) (x y : α) : psiPair f s(x, y) = psi (f x) (f y) :=
  rfl

/-! ## Unordered pairs versus ordered pairs -/

/-- The sum over unordered pairs `{x,y} ⊂ C` (`x ≠ y`) is half the sum over ordered
pairs, because `Ψ` is symmetric and vanishes on the diagonal. -/
theorem sum_unordered_pairs [DecidableEq α] (C : Finset α) (f : α → ℝ) :
    ∑ p ∈ C.sym2 with ¬ p.IsDiag, psiPair f p
      = ∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y) / 2 := by
  -- ordered double sum = sum over the off-diagonal
  have hfull : ∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y)
      = ∑ q ∈ C.offDiag, psi (f q.1) (f q.2) := by
    rw [← Finset.sum_product' (f := fun x y => psi (f x) (f y)), ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag C)]
    have h0 : ∑ q ∈ C.diag, psi (f q.1) (f q.2) = 0 :=
      Finset.sum_eq_zero fun q hq => by
        rw [Finset.mem_diag] at hq
        rw [hq.2, psi_self]
    rw [h0, zero_add]
  -- the off-diagonal sum, fibred over `Sym2.mk`
  have hmaps : ∀ q : α × α, q ∈ C.offDiag →
      s(q.1, q.2) ∈ C.sym2.filter fun p => ¬ p.IsDiag := by
    intro q hq
    rw [Finset.mem_filter]
    rw [Finset.mem_offDiag] at hq
    obtain ⟨q1, q2⟩ := q
    exact ⟨Finset.mk_mem_sym2_iff.mpr ⟨hq.1, hq.2.1⟩,
      by rw [Sym2.mk_isDiag_iff]; exact hq.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hfull
  have hfib : ∀ p ∈ C.sym2.filter (fun p => ¬ p.IsDiag),
      ∑ q ∈ C.offDiag with s(q.1, q.2) = p, psi (f q.1) (f q.2) = 2 * psiPair f p := by
    intro p hp
    induction p using Sym2.inductionOn with
    | hf a b =>
      rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at hp
      obtain ⟨⟨ha, hb⟩, hab⟩ := hp
      have hset : (C.offDiag.filter fun q => s(q.1, q.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨q1, q2⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hb, ha, fun h => hab h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      have hne : (a, b) ∉ ({(b, a)} : Finset (α × α)) := by
        rw [Finset.mem_singleton, Prod.mk.injEq]
        exact fun h => hab h.1
      rw [hset, Finset.sum_insert hne, Finset.sum_singleton, psiPair_mk, psi_comm (f b) (f a)]
      ring
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum] at hfull
  have hhalf : ∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y) / 2
      = (∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y)) / 2 := by
    simp only [← Finset.sum_div]
  rw [hhalf, hfull]
  ring

/-! ## Lemma `lem:clique` (Dissipation inside a clique) -/

/-- Ordered-pair form of (cliquediss): `|C|² Ent_{Unif(C)}(f) ≤ ½ ∑_{x,y∈C} Ψ(f x, f y)`,
for any finite set `C` of an arbitrary type and `f > 0` on `C` only. -/
theorem clique_dissipation_ordered (C : Finset α) (f : α → ℝ) (hf : ∀ x ∈ C, 0 < f x) :
    (C.card : ℝ) ^ 2 * entU C f ≤ ∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y) / 2 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [entU, avgU]
  · have hd : (0 : ℝ) < C.card := by exact_mod_cast C.card_pos.mpr hC
    have hS : (0 : ℝ) < ∑ x ∈ C, f x := Finset.sum_pos hf hC
    have ha : (0 : ℝ) < (∑ x ∈ C, f x) / C.card := div_pos hS hd
    have inner : ∀ x : α, ∑ y ∈ C, psi (f x) (f y)
        = (C.card : ℝ) * (f x * Real.log (f x)) + (∑ y ∈ C, f y * Real.log (f y))
          - f x * (∑ y ∈ C, Real.log (f y)) - (∑ y ∈ C, f y) * Real.log (f x) := by
      intro x
      have hexp : ∀ y ∈ C, psi (f x) (f y)
          = f x * Real.log (f x) + f y * Real.log (f y)
            - f x * Real.log (f y) - f y * Real.log (f x) := by
        intro y _
        simp only [psi]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul]
    have key : ∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y)
        = 2 * ((C.card : ℝ) * (∑ x ∈ C, f x * Real.log (f x))
            - (∑ x ∈ C, f x) * (∑ x ∈ C, Real.log (f x))) := by
      rw [Finset.sum_congr rfl fun x _ => inner x]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum]
      ring
    have lhs_eq : (C.card : ℝ) ^ 2 * entU C f
        = (C.card : ℝ) * (∑ x ∈ C, f x * Real.log (f x))
          - (C.card : ℝ) * (∑ x ∈ C, f x) * Real.log ((∑ x ∈ C, f x) / C.card) := by
      simp only [entU, avgU]
      field_simp
    -- Jensen for the concave `log`, via `log t ≤ t − 1`
    have jensen : (∑ x ∈ C, Real.log (f x))
        ≤ (C.card : ℝ) * Real.log ((∑ x ∈ C, f x) / C.card) := by
      have hpt : ∀ x ∈ C, Real.log (f x)
          ≤ Real.log ((∑ x ∈ C, f x) / C.card)
            + (f x / ((∑ x ∈ C, f x) / C.card) - 1) := by
        intro x hx
        have h := Real.log_le_sub_one_of_pos (div_pos (hf x hx) ha)
        rw [Real.log_div (hf x hx).ne' ha.ne'] at h
        linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      have hsplit : ∑ x ∈ C, (f x / ((∑ x ∈ C, f x) / C.card) - 1)
          = (∑ x ∈ C, f x) / ((∑ x ∈ C, f x) / C.card) - C.card := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      have hcancel : (∑ x ∈ C, f x) / ((∑ x ∈ C, f x) / (C.card : ℝ)) = (C.card : ℝ) := by
        field_simp
      rw [hsplit, hcancel] at hsum
      linarith
    have rhs_half : ∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y) / 2
        = (∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y)) / 2 := by
      simp only [← Finset.sum_div]
    rw [rhs_half, key, lhs_eq]
    have hmul := mul_le_mul_of_nonneg_left jensen hS.le
    linarith [hmul]

/-- **Lemma `lem:clique`, eq. (cliquediss)**, exactly as in the paper: for any finite set
`C` (of an arbitrary type), with `d = |C|`, and `f > 0` on `C`,
`∑_{{x,y} ⊂ C} Ψ(f x, f y) ≥ d² Ent_{Unif(C)}(f)`, the sum over unordered pairs of
distinct elements of `C`. -/
theorem clique_dissipation_general [DecidableEq α] (C : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ C, 0 < f x) :
    (C.card : ℝ) ^ 2 * entU C f ≤ ∑ p ∈ C.sym2 with ¬ p.IsDiag, psiPair f p := by
  rw [sum_unordered_pairs]
  exact clique_dissipation_ordered C f hf

/-! ## Lemma `lem:subset` (Entropy of a subset) -/

/-- `φ_c(u) = u log u − u log c − u + c = c φ(u/c) ≥ 0` for `c > 0`, `u ≥ 0`. -/
lemma phi_c_nonneg {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    0 ≤ u * Real.log u - u * Real.log c - u + c := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simpa using hc.le
  · have h := Real.log_le_sub_one_of_pos (div_pos hc hu')
    rw [Real.log_div hc.ne' hu'.ne'] at h
    have h2 : u * (Real.log c - Real.log u) ≤ u * (c / u - 1) :=
      mul_le_mul_of_nonneg_left h hu'.le
    have h3 : u * (c / u - 1) = c - u := by
      field_simp
    linarith [h2, h3]

lemma sum_phi_c_expand (A : Finset α) (g : α → ℝ) (c : ℝ) :
    ∑ x ∈ A, (g x * Real.log (g x) - g x * Real.log c - g x + c)
      = (∑ x ∈ A, g x * Real.log (g x)) - (∑ x ∈ A, g x) * Real.log c
        - (∑ x ∈ A, g x) + (A.card : ℝ) * c := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]

/-- `F(A) = |A| Ent_{Unif(A)}(g)` equals `F_c(A)` at the mean `c = G_A/|A|`. -/
lemma card_mul_entU_eq_sum_phi (A : Finset α) (hA : A.Nonempty) (g : α → ℝ) :
    (A.card : ℝ) * entU A g
      = ∑ x ∈ A, (g x * Real.log (g x) - g x * Real.log (avgU A g) - g x + avgU A g) := by
  have hd : (0 : ℝ) < A.card := by exact_mod_cast A.card_pos.mpr hA
  rw [sum_phi_c_expand]
  simp only [entU, avgU]
  field_simp
  ring

/-- `F(A) ≤ F_c(A)` for every `c > 0` (paper: `F(A) = inf_{c>0} F_c(A)`), with `g ≥ 0`
on `A` only. -/
lemma card_mul_entU_le_sum_phi (A : Finset α) (g : α → ℝ) (hg : ∀ x ∈ A, 0 ≤ g x)
    {c : ℝ} (hc : 0 < c) :
    (A.card : ℝ) * entU A g
      ≤ ∑ x ∈ A, (g x * Real.log (g x) - g x * Real.log c - g x + c) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have hd : (0 : ℝ) < A.card := by exact_mod_cast A.card_pos.mpr hA
    have hG : (0 : ℝ) ≤ ∑ x ∈ A, g x := Finset.sum_nonneg hg
    have havg : (A.card : ℝ) * avgU A g = ∑ x ∈ A, g x := by
      simp only [avgU]
      field_simp
    rw [card_mul_entU_eq_sum_phi A hA g, sum_phi_c_expand A g (avgU A g),
      sum_phi_c_expand A g c]
    rcases eq_or_lt_of_le hG with hG0 | hGpos
    · rw [← hG0] at havg ⊢
      rw [havg]
      have hcc : (0 : ℝ) ≤ (A.card : ℝ) * c := by positivity
      simp only [zero_mul, sub_zero, add_zero]
      linarith
    · have ha : (0 : ℝ) < avgU A g := by
        simp only [avgU]
        exact div_pos hGpos hd
      have h := Real.log_le_sub_one_of_pos (div_pos hc ha)
      rw [Real.log_div hc.ne' ha.ne'] at h
      have h2 := mul_le_mul_of_nonneg_left h hGpos.le
      have h3 : (∑ x ∈ A, g x) * (c / avgU A g) = (A.card : ℝ) * c := by
        rw [← havg]
        field_simp
      linarith [h2, h3, havg]

/-- **Lemma `lem:subset`, eq. (subset)**, exactly as in the paper: for finite sets
`S ⊆ C` (of an arbitrary type), with `s = |S|`, `d = |C|`, and `g ≥ 0` on `C`,
`s · Ent_{Unif(S)}(g) ≤ d · Ent_{Unif(C)}(g)`. -/
theorem entU_subset (S C : Finset α) (hSC : S ⊆ C) (g : α → ℝ) (hg : ∀ x ∈ C, 0 ≤ g x) :
    (S.card : ℝ) * entU S g ≤ (C.card : ℝ) * entU C g := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · exact le_of_eq (by rw [Finset.subset_empty.mp hSC])
  · have hd : (0 : ℝ) < C.card := by exact_mod_cast C.card_pos.mpr hC
    have hG : (0 : ℝ) ≤ ∑ x ∈ C, g x := Finset.sum_nonneg hg
    have havg : (0 : ℝ) ≤ avgU C g := by
      simp only [avgU]
      exact div_nonneg hG hd.le
    rcases eq_or_lt_of_le havg with h0 | hpos
    · -- `G_C = 0`: then `g ≡ 0` on `C` and both sides vanish
      have hsum0 : ∑ x ∈ C, g x = 0 := by
        have h1 : (∑ x ∈ C, g x) / (C.card : ℝ) = 0 := by
          simpa [avgU] using h0.symm
        rcases div_eq_zero_iff.mp h1 with h2 | h2
        · exact h2
        · exact absurd h2 hd.ne'
      have hg0 : ∀ x ∈ C, g x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hg).mp hsum0
      have hzero : ∀ A : Finset α, A ⊆ C → entU A g = 0 := by
        intro A hA
        have h1 : ∑ x ∈ A, g x * Real.log (g x) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [hg0 x (hA hx)]; ring
        have h2 : ∑ x ∈ A, g x = 0 := Finset.sum_eq_zero fun x hx => hg0 x (hA hx)
        simp [entU, avgU, h1, h2]
      rw [hzero S hSC, hzero C (Finset.Subset.refl C)]
      simp
    · calc (S.card : ℝ) * entU S g
          ≤ ∑ x ∈ S, (g x * Real.log (g x) - g x * Real.log (avgU C g) - g x
              + avgU C g) :=
            card_mul_entU_le_sum_phi S g (fun x hx => hg x (hSC hx)) hpos
        _ ≤ ∑ x ∈ C, (g x * Real.log (g x) - g x * Real.log (avgU C g) - g x
              + avgU C g) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSC fun x hx _ =>
              phi_c_nonneg hpos (hg x hx)
        _ = (C.card : ℝ) * entU C g := (card_mul_entU_eq_sum_phi C hC g).symm

end EntropyLemmas
end DyckCert
