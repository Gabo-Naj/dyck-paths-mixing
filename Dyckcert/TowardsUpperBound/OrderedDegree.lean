/-
Paper §`sec:cliques` (eq. `eq:budget`) and §`sec:ordered`: the facet dissipation
budget and the ordered-degree lemma, as inputs to the one-sided factorization of
§`sec:oneside`.

* §1  Elementary entropy facts: `entOn` is nonnegative and vanishes on
  singletons.
* §2  The dissipation budget (paper eq. `eq:budget`): summing `clique_dissipation`
  over the facets, `∑_I d(I)² · Ent_{C_I}(f) ≤ |D_n| · D_n(f)`.
* §3  The ordered-degree lemma (paper Lemma `lem:ordered`): `j ≤ d(I_j(B))`, i.e.
  `upRank n x b ≤ cdeg n ((upSet n x).erase b)`.
-/
import Dyckcert.CompletionCliques.Cliques
import Dyckcert.SpectralGap.OddSector
namespace DyckCert
namespace Cliques

open Finset
open TwoEnded Marginals

/-! ## §1  Elementary entropy facts -/

/-- `u log u − u log c − u + c ≥ 0` for `c > 0`, `u ≥ 0`. -/
lemma phi_nonneg' {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    0 ≤ u * Real.log u - u * Real.log c - u + c := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simpa using hc.le
  · have h := Real.log_le_sub_one_of_pos (div_pos hc hu')
    rw [Real.log_div hc.ne' hu'.ne'] at h
    have h2 : u * (Real.log c - Real.log u) ≤ u * (c / u - 1) :=
      mul_le_mul_of_nonneg_left h hu'.le
    have h3 : u * (c / u - 1) = c - u := by field_simp
    linarith [h2, h3]

/-- **The entropy of a nonnegative function is nonnegative** (Jensen for
`u ↦ u log u`). -/
lemma entOn_nonneg (n : ℕ) (C : Finset (DyckWordN n)) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ entOn n C f := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [entOn, avgOn]
  · have hd : (0 : ℝ) < C.card := by exact_mod_cast C.card_pos.mpr hC
    have hG : (0 : ℝ) ≤ ∑ x ∈ C, f x := Finset.sum_nonneg fun x _ => hf x
    set c := avgOn n C f with hcdef
    have hc0 : 0 ≤ c := by rw [hcdef]; exact div_nonneg hG hd.le
    rcases eq_or_lt_of_le hc0 with hc | hc
    · have h1 : (∑ x ∈ C, f x) / (C.card : ℝ) = 0 := hc.symm
      have hsum0 : ∑ x ∈ C, f x = 0 := by
        rcases div_eq_zero_iff.mp h1 with h2 | h2
        · exact h2
        · exact absurd h2 hd.ne'
      have hf0 : ∀ x ∈ C, f x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hf x).mp hsum0
      have h2 : ∑ x ∈ C, f x * Real.log (f x) = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hf0 x hx]; ring
      simp [entOn, avgOn, h2, hsum0]
    · have hpt : ∀ x ∈ C, 0 ≤ f x * Real.log (f x) - f x * Real.log c - f x + c :=
        fun x _ => phi_nonneg' hc (hf x)
      have hsum := Finset.sum_nonneg hpt
      have hexp : ∑ x ∈ C, (f x * Real.log (f x) - f x * Real.log c - f x + c)
          = (∑ x ∈ C, f x * Real.log (f x)) - (∑ x ∈ C, f x) * Real.log c
            - (∑ x ∈ C, f x) + (C.card : ℝ) * c := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have havg : (C.card : ℝ) * c = ∑ x ∈ C, f x := by
        rw [hcdef]; simp only [avgOn]; field_simp
      rw [hexp, ← havg] at hsum
      have hkey : (C.card : ℝ) * (c * Real.log c) ≤ ∑ x ∈ C, f x * Real.log (f x) := by
        nlinarith [hsum]
      have hfinal : entOn n C f
          = (∑ x ∈ C, f x * Real.log (f x)) / (C.card : ℝ) - c * Real.log c := by
        simp only [entOn, avgOn, hcdef]
      rw [hfinal, sub_nonneg, le_div_iff₀ hd]
      linarith [hkey]

/-- The entropy of any function on a singleton vanishes. -/
lemma entOn_singleton (n : ℕ) (x : DyckWordN n) (f : DyckWordN n → ℝ) :
    entOn n {x} f = 0 := by
  simp [entOn, avgOn]

/-! ## §2  The dissipation budget (paper eq. `eq:budget`) -/

/-- **The cliques partition the legal edges**: the ordered-pair `Ψ`-sum over
the cliques of all facets equals the ordered-pair `Ψ`-sum over legal edges.
Every ordered adjacent pair lies in exactly one completion clique
(`clique_filter_of_adj`), non-adjacent distinct pairs lie in none
(`clique_filter_of_not_adj`), and the diagonal contributes `0` to both sides
(`psi_self`). -/
lemma sum_facet_psi (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
        ∑ x ∈ clique n I, ∑ y ∈ clique n I, psi (f x) (f y)
      = ∑ x, ∑ y, if Adj n x y then psi (f x) (f y) else 0 := by
  classical
  have hstep1 : ∀ I : Finset (Fin (2 * n)),
      ∑ x ∈ clique n I, ∑ y ∈ clique n I, psi (f x) (f y)
        = ∑ x : DyckWordN n, ∑ y : DyckWordN n,
            if x ∈ clique n I ∧ y ∈ clique n I then psi (f x) (f y) else 0 := by
    intro I
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ clique n I)]
    have hz : ∑ x ∈ univ.filter (fun x => x ∉ clique n I), ∑ y : DyckWordN n,
        (if x ∈ clique n I ∧ y ∈ clique n I then psi (f x) (f y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_
      rw [mem_filter] at hx
      rw [if_neg (fun h => hx.2 h.1)]
    rw [hz, add_zero, Finset.filter_mem_eq_inter, univ_inter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun y => y ∈ clique n I)]
    have hz2 : ∑ y ∈ univ.filter (fun y => y ∉ clique n I),
        (if x ∈ clique n I ∧ y ∈ clique n I then psi (f x) (f y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [mem_filter] at hy
      rw [if_neg (fun h => hy.2 h.2)]
    rw [hz2, add_zero, Finset.filter_mem_eq_inter, univ_inter]
    exact Finset.sum_congr rfl fun y hy => (if_pos ⟨hx, hy⟩).symm
  rw [Finset.sum_congr rfl fun I _ => hstep1 I, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  rcases eq_or_ne x y with rfl | hne
  · rw [psi_self, smul_zero, if_neg (fun h => h.1 rfl)]
  · by_cases hAdj : Adj n x y
    · rw [clique_filter_of_adj n hAdj, if_pos hAdj, Finset.card_singleton, one_smul]
    · rw [clique_filter_of_not_adj n hn hne hAdj, if_neg hAdj, Finset.card_empty,
        zero_smul]

/-- **The dissipation budget** (paper eq. `eq:budget`): summing the clique
dissipation bound over all facets,
`∑_I d(I)² · Ent_{C_I}(f) ≤ |D_n| · D_n(f)`. -/
theorem facet_budget (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 < f x) :
    ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
        (cdeg n I : ℝ) ^ 2 * entOn n (clique n I) f
      ≤ (Fintype.card (DyckWordN n) : ℝ) * diss n f := by
  classical
  have h1 : ∀ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
      (cdeg n I : ℝ) ^ 2 * entOn n (clique n I) f
        ≤ ∑ x ∈ clique n I, ∑ y ∈ clique n I, psi (f x) (f y) / 2 :=
    fun I _ => clique_dissipation n (clique n I) f hf
  have h2 := Finset.sum_le_sum h1
  have h3 : ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
      ∑ x ∈ clique n I, ∑ y ∈ clique n I, psi (f x) (f y) / 2
      = (∑ x, ∑ y, if Adj n x y then psi (f x) (f y) else 0) / 2 := by
    rw [← sum_facet_psi n hn f, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_div]
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    have hpos : 0 < Fintype.card (DyckWordN n) :=
      Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
    exact_mod_cast hpos
  have h4 : (∑ x, ∑ y, if Adj n x y then psi (f x) (f y) else 0) / 2
      = (Fintype.card (DyckWordN n) : ℝ) * diss n f := by
    unfold diss
    field_simp
  calc ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
        (cdeg n I : ℝ) ^ 2 * entOn n (clique n I) f
      ≤ ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
          ∑ x ∈ clique n I, ∑ y ∈ clique n I, psi (f x) (f y) / 2 := h2
    _ = (∑ x, ∑ y, if Adj n x y then psi (f x) (f y) else 0) / 2 := h3
    _ = (Fintype.card (DyckWordN n) : ℝ) * diss n f := h4

/-! ## §3  The ordered-degree lemma (paper Lemma `lem:ordered`) -/

/-- An up-step has rank at least `1`. -/
lemma upRank_pos (n : ℕ) (x : DyckWordN n) (b : Fin (2 * n)) (hb : x.1 b = true) :
    1 ≤ upRank n x b :=
  Finset.card_pos.mpr ⟨b, by simp [hb]⟩

/-- Ranks never exceed `n`. -/
lemma upRank_le (n : ℕ) (x : DyckWordN n) (b : Fin (2 * n)) : upRank n x b ≤ n := by
  have hsub : (univ.filter fun j : Fin (2 * n) => j ≤ b ∧ x.1 j = true)
      ⊆ upSet n x := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp [mem_upSet, hj.2]
  have h := Finset.card_le_card hsub
  rwa [card_upSet] at h

/-- Closed form for the height in front of the `j`-th up-step:
`H_b = 2j − 2 − b` (0-indexed positions, paper eq. `eq:hclosed`). -/
lemma height_before_up (n : ℕ) (x : DyckWordN n) (b : Fin (2 * n))
    (hb : x.1 b = true) :
    height n x.1 (b : ℕ) = 2 * (upRank n x b : ℤ) - 2 - (b : ℕ) := by
  have h1 : height n x.1 ((b : ℕ) + 1) = height n x.1 (b : ℕ) + 1 := by
    rw [height_succ n x.1 (b : ℕ) b.isLt]
    simp [hb]
  have h2 := height_eq_upCount n x.1 (k := (b : ℕ) + 1) (by omega)
  rw [← upRank_eq_upCount] at h2
  omega

/-- The number of down-steps strictly before an up-step of rank `j` at
position `b` is `b − j + 1`. -/
lemma downCount_before (n : ℕ) (x : DyckWordN n) (b : Fin (2 * n))
    (hb : x.1 b = true) :
    ((univ.filter fun p : Fin (2 * n) =>
        (p : ℕ) < (b : ℕ) ∧ x.1 p = false).card : ℤ)
      = (b : ℕ) - (upRank n x b : ℤ) + 1 := by
  have hsplit := card_filter_lt_split (2 * n) (b : ℕ) x.1
  rw [min_eq_left (le_of_lt b.isLt)] at hsplit
  have h1 := height_eq_upCount n x.1 (k := (b : ℕ)) (le_of_lt b.isLt)
  have h2 := height_before_up n x b hb
  have h3 : upCount n x.1 (b : ℕ)
      = (univ.filter fun p : Fin (2 * n) =>
          (p : ℕ) < (b : ℕ) ∧ x.1 p = true).card := rfl
  omega

/-- **First passages after `b`** (the family `t_ℓ` of paper Lemma `lem:ordered`): for
each level `1 ≤ ℓ ≤ H_b` there is a down-step at some position `p > b` whose
height after `p+1` letters is exactly `ℓ`, with the corridor `(b, p]` at
height `≥ 2` throughout. -/
lemma first_passage (n : ℕ) (x : DyckWordN n) (b : Fin (2 * n))
    (hb : x.1 b = true) (ℓ : ℕ) (hl1 : 1 ≤ ℓ)
    (hlh : (ℓ : ℤ) ≤ height n x.1 (b : ℕ)) :
    ∃ p : Fin (2 * n), (b : ℕ) < (p : ℕ) ∧ x.1 p = false ∧
      height n x.1 ((p : ℕ) + 1) = (ℓ : ℤ) ∧
      ∀ k : ℕ, (b : ℕ) < k → k ≤ (p : ℕ) → 2 ≤ height n x.1 k := by
  classical
  have hcat := catalan_bound n x b hb
  have hrle := upRank_le n x b
  have hb2 : (b : ℕ) + 2 ≤ 2 * n := le_trans hcat (by omega)
  have hend : height n x.1 (2 * n) = 0 := x.2.2
  have hex : ∃ t : ℕ, (b : ℕ) + 2 ≤ t ∧ height n x.1 t ≤ (ℓ : ℤ) :=
    ⟨2 * n, hb2, by rw [hend]; exact_mod_cast Nat.zero_le ℓ⟩
  obtain ⟨t, ht1, ht2, htle, hmin⟩ : ∃ t : ℕ, (b : ℕ) + 2 ≤ t ∧
      height n x.1 t ≤ (ℓ : ℤ) ∧ t ≤ 2 * n ∧
      ∀ k : ℕ, (b : ℕ) + 2 ≤ k → k < t → (ℓ : ℤ) < height n x.1 k := by
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, h1, h2,
      Nat.find_le ⟨hb2, by rw [hend]; exact_mod_cast Nat.zero_le ℓ⟩, ?_⟩
    intro k hk1 hk2
    have hnp := Nat.find_min hex hk2
    rw [not_and] at hnp
    have h3 := hnp hk1
    omega
  have hstep1 : height n x.1 ((b : ℕ) + 1) = height n x.1 (b : ℕ) + 1 := by
    rw [height_succ n x.1 (b : ℕ) b.isLt]
    simp [hb]
  have hprev : (ℓ : ℤ) < height n x.1 (t - 1) := by
    rcases eq_or_lt_of_le ht1 with heq | hlt
    · have hteq : t - 1 = (b : ℕ) + 1 := by omega
      rw [hteq]
      omega
    · exact hmin (t - 1) (by omega) (by omega)
  have htpos : t - 1 < 2 * n := by omega
  have hstept := height_succ n x.1 (t - 1) htpos
  rw [show t - 1 + 1 = t by omega] at hstept
  have hdown : x.1 ⟨t - 1, htpos⟩ = false := by
    by_contra hcon
    rw [Bool.not_eq_false] at hcon
    rw [hcon] at hstept
    simp at hstept
    omega
  rw [hdown] at hstept
  simp at hstept
  refine ⟨⟨t - 1, htpos⟩, by show (b : ℕ) < t - 1; omega, hdown, ?_, ?_⟩
  · show height n x.1 (t - 1 + 1) = (ℓ : ℤ)
    rw [show t - 1 + 1 = t by omega]
    omega
  · intro k hk1 hk2
    have hk2' : k ≤ t - 1 := hk2
    rcases Nat.lt_or_ge k ((b : ℕ) + 2) with hsmall | hbig
    · rw [show k = (b : ℕ) + 1 by omega]
      omega
    · have := hmin k hbig (by omega)
      omega

/-- **The three families of legal insertion positions** (paper Lemma `lem:ordered`):
`b` itself, the down-steps before `b`, and the first passages after `b`
together form a set of `upRank n x b` positions, each yielding a legal
transposition with `b`. -/
lemma insertion_families (n : ℕ) (x : DyckWordN n) (b : Fin (2 * n))
    (hb : x.1 b = true) :
    ∃ U : Finset (Fin (2 * n)), U.card = upRank n x b ∧
      ∀ p ∈ U, p = b ∨ (x.1 p = false ∧ IsDyck n (swapWord n x.1 b p)) := by
  classical
  have hH0 : (0 : ℤ) ≤ height n x.1 (b : ℕ) := x.2.1 (b : ℕ) (le_of_lt b.isLt)
  have hHval := height_before_up n x b hb
  have hcat := catalan_bound n x b hb
  have hHcast : (((height n x.1 (b : ℕ)).toNat : ℤ))
      = height n x.1 (b : ℕ) := Int.toNat_of_nonneg hH0
  have hDcard := downCount_before n x b hb
  set H : ℕ := (height n x.1 (b : ℕ)).toNat with hHdef
  set D : Finset (Fin (2 * n)) :=
    univ.filter (fun p => (p : ℕ) < (b : ℕ) ∧ x.1 p = false) with hDdef
  have hfp : ∀ ℓ : ℕ, ∃ p : Fin (2 * n), 1 ≤ ℓ → ℓ ≤ H →
      ((b : ℕ) < (p : ℕ) ∧ x.1 p = false ∧
        height n x.1 ((p : ℕ) + 1) = (ℓ : ℤ) ∧
        IsDyck n (swapWord n x.1 b p)) := by
    intro ℓ
    by_cases hc : 1 ≤ ℓ ∧ ℓ ≤ H
    · obtain ⟨p, hp1, hp2, hp3, hcorr⟩ := first_passage n x b hb ℓ hc.1 (by omega)
      exact ⟨p, fun _ _ => ⟨hp1, hp2, hp3, isDyck_swap_of_lower x.1 x.2 b p
        (by simp only [Fin.lt_def]; exact hp1) hb hp2 hcorr⟩⟩
    · exact ⟨b, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose g hg using hfp
  set T : Finset (Fin (2 * n)) := (Finset.Icc 1 H).image g with hTdef
  refine ⟨insert b (D ∪ T), ?_, ?_⟩
  · have hginj : Set.InjOn g ↑(Finset.Icc 1 H) := by
      intro ℓ hℓ ℓ' hℓ' heq
      rw [Finset.coe_Icc, Set.mem_Icc] at hℓ hℓ'
      obtain ⟨-, -, h3, -⟩ := hg ℓ hℓ.1 hℓ.2
      obtain ⟨-, -, h3', -⟩ := hg ℓ' hℓ'.1 hℓ'.2
      have hll : (ℓ : ℤ) = (ℓ' : ℤ) := by rw [← h3, heq, h3']
      exact_mod_cast hll
    have hTcard : T.card = H := by
      rw [hTdef, Finset.card_image_of_injOn hginj, Nat.card_Icc]
      omega
    have hbD : b ∉ D := by
      rw [hDdef]
      simp only [mem_filter, mem_univ, true_and, not_and]
      intro h
      exact absurd h (lt_irrefl _)
    have hbT : b ∉ T := by
      rw [hTdef]
      intro hmem
      obtain ⟨ℓ, hℓ, hgb⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_Icc] at hℓ
      obtain ⟨h1, -, -, -⟩ := hg ℓ hℓ.1 hℓ.2
      rw [hgb] at h1
      omega
    have hDT : Disjoint D T := by
      rw [Finset.disjoint_left]
      intro p hpD hpT
      rw [hDdef] at hpD
      simp only [mem_filter, mem_univ, true_and] at hpD
      rw [hTdef] at hpT
      obtain ⟨ℓ, hℓ, hgp⟩ := Finset.mem_image.mp hpT
      rw [Finset.mem_Icc] at hℓ
      obtain ⟨h1, -, -, -⟩ := hg ℓ hℓ.1 hℓ.2
      rw [hgp] at h1
      omega
    rw [Finset.card_insert_of_notMem
        (fun hmem => (Finset.mem_union.mp hmem).elim hbD hbT),
      Finset.card_union_of_disjoint hDT, hTcard]
    omega
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Or.inl rfl
    · refine Or.inr ?_
      rcases Finset.mem_union.mp hp' with hpD | hpT
      · rw [hDdef] at hpD
        simp only [mem_filter, mem_univ, true_and] at hpD
        refine ⟨hpD.2, ?_⟩
        have h := isDyck_swap_of_lt x.1 x.2 p b
          (by simp only [Fin.lt_def]; exact hpD.1) hpD.2 hb
        rwa [swapWord_comm] at h
      · rw [hTdef] at hpT
        obtain ⟨ℓ, hℓ, hgp⟩ := Finset.mem_image.mp hpT
        rw [Finset.mem_Icc] at hℓ
        obtain ⟨-, h2, -, h4⟩ := hg ℓ hℓ.1 hℓ.2
        rw [hgp] at h2 h4
        exact ⟨h2, h4⟩

/-- **The ordered-degree lemma** (paper Lemma `lem:ordered`): deleting the `j`-th
up-step of a Dyck word leaves a facet with at least `j` completions:
`upRank n x b ≤ d((upSet x) \ {b})`. -/
theorem ordered_degree (n : ℕ) (x : DyckWordN n) (b : Fin (2 * n))
    (hb : x.1 b = true) :
    upRank n x b ≤ cdeg n ((upSet n x).erase b) := by
  classical
  obtain ⟨U, hUcard, hU⟩ := insertion_families n x b hb
  set Φ : Fin (2 * n) → DyckWordN n := fun p =>
    if h : IsDyck n (swapWord n x.1 b p) then ⟨swapWord n x.1 b p, h⟩ else x
    with hΦdef
  have hswapbb : swapWord n x.1 b b = x.1 := by
    funext m
    simp [swapWord, Equiv.swap_self]
  have hkey : ∀ p ∈ U, upSet n (Φ p) = insert p ((upSet n x).erase b) := by
    intro p hp
    rcases hU p hp with rfl | ⟨hpf, hpd⟩
    · have hdyck : IsDyck n (swapWord n x.1 p p) := by rw [hswapbb]; exact x.2
      have hΦb : Φ p = x := by
        simp only [hΦdef]
        rw [dif_pos hdyck]
        exact Subtype.ext hswapbb
      rw [hΦb, Finset.insert_erase (by simp [mem_upSet, hb])]
    · have hne : b ≠ p := fun h => by
        rw [← h, hb] at hpf
        exact Bool.noConfusion hpf
      refine upSet_of_swapWord n x (Φ p) b p hne hb hpf ?_
      show (Φ p).1 = swapWord n x.1 b p
      simp only [hΦdef]
      rw [dif_pos hpd]
  have hnotinI : ∀ p ∈ U, p ∉ (upSet n x).erase b := by
    intro p hp
    rcases hU p hp with rfl | ⟨hpf, -⟩
    · exact Finset.notMem_erase p _
    · intro hmem
      have hup := Finset.mem_of_mem_erase hmem
      rw [mem_upSet] at hup
      rw [hup] at hpf
      exact Bool.noConfusion hpf
  have hmem : ∀ p ∈ U, Φ p ∈ clique n ((upSet n x).erase b) := by
    intro p hp
    rw [mem_clique, hkey p hp]
    exact Finset.subset_insert p _
  have hinj : Set.InjOn Φ ↑U := by
    intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    have h1 := hkey p hp
    have h2 := hkey q hq
    rw [hpq, h2] at h1
    have hpmem : p ∈ insert q ((upSet n x).erase b) := by
      rw [h1]
      exact Finset.mem_insert_self p _
    rcases Finset.mem_insert.mp hpmem with h | h
    · exact h
    · exact absurd h (hnotinI p hp)
  have hfin := Finset.card_le_card_of_injOn Φ hmem hinj
  rw [hUcard] at hfin
  exact hfin

end Cliques
end DyckCert
