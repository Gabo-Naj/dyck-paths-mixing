/-
Step (1) of paper Appendix A, "Swaps pay for the variance left after a reveal":
`(m+1) · E Var(f | X) ≤ 𝓔(f)` and the same for `Y`, from the matroid deletion
inequality `MatroidPoincare.Statement` applied to every prefix atom.
-/
import Dyckcert.SpectralGap.GapTwelve.Assembly
namespace DyckCert
namespace GapTwelve

open Finset MatroidPoincare Cliques OneSided

variable {n : ℕ}

/-- Transport of the spread along `upSet`. -/
lemma varSum_image_upSet (A : Finset (DyckWordN n)) (f : DyckWordN n → ℝ) :
    varSum (A.image (upSet n)) (liftF n f) = varSum A f := by
  have hcard : (A.image (upSet n)).card = A.card :=
    Finset.card_image_of_injOn fun z₁ _ z₂ _ h => upSet_injective n h
  have hsum : ∑ B ∈ A.image (upSet n), liftF n f B = ∑ z ∈ A, f z := by
    rw [sum_image_upSet]
    exact Finset.sum_congr rfl fun z _ => liftF_upSet n f z
  unfold varSum
  rw [hsum, hcard, sum_image_upSet]
  exact Finset.sum_congr rfl fun z _ => by rw [liftF_upSet]

/-- The facets of a family of `n`-sets are `(n−1)`-sets. -/
lemma facets_subset (ℬ : Finset (Finset (Fin (2 * n)))) (hℬ : ∀ B ∈ ℬ, B.card = n) :
    facets ℬ ⊆ (univ : Finset (Fin (2 * n))).powersetCard (n - 1) := by
  intro T hT
  simp only [facets, mem_biUnion, mem_image] at hT
  obtain ⟨B, hB, e, he, rfl⟩ := hT
  rw [mem_powersetCard]
  exact ⟨subset_univ _, by rw [card_erase_of_mem he, hℬ B hB]⟩

/-- **The deletion inequality on one prefix atom** (paper:
`|A_x| Var(f | X = x) ≤ ∑_T V(F_{T,x})`). -/
lemma atom_poincare (hMP : MatroidPoincare.Statement) (m : ℕ) (hm : m ≤ n)
    (x₀ : DyckWordN n) (f : DyckWordN n → ℝ) :
    varSum (univ.filter fun z => prefixKey n m z = prefixKey n m x₀) f ≤
      ∑ T ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
        varSum ((univ.filter fun z => prefixKey n m z = prefixKey n m x₀).filter
          fun z => T ⊆ upSet n z) f := by
  set A := univ.filter fun z => prefixKey n m z = prefixKey n m x₀ with hA
  have hne : (A.image (upSet n)).Nonempty :=
    ⟨upSet n x₀, mem_image_of_mem _ (by simp [hA])⟩
  have hcard : ∀ B ∈ A.image (upSet n), B.card = n := by
    intro B hB
    obtain ⟨z, -, rfl⟩ := mem_image.mp hB
    exact card_upSet n z
  have h := hMP (Fin (2 * n)) (A.image (upSet n)) n hne hcard (exchange_atom n m hm x₀)
    (liftF n f)
  rw [varSum_image_upSet] at h
  refine le_trans h ?_
  have hc : ∀ T, varSum (completions (A.image (upSet n)) T) (liftF n f)
      = varSum (A.filter fun z => T ⊆ upSet n z) f := by
    intro T
    rw [completions, image_filter_subset, varSum_image_upSet]
  simp only [hc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (facets_subset _ hcard)
    fun _ _ _ => varSum_nonneg _ _

/-- **Small cliques do not split inside an atom** (paper: "an allowed insertion comes
after the first `m` up-steps, so `|C_T| ≥ m+1`"): if `d(T) ≤ m`, each atom meets `C_T`
in at most one word.  This is the ordered-degree lemma `d(I_j(B)) ≥ j` with `j > m`. -/
lemma atom_clique_card_le_one (hn : 1 ≤ n) (m : ℕ) (T : Finset (Fin (2 * n)))
    (hT : T.card = n - 1) (hdeg : cdeg n T ≤ m) (k : Finset (Fin (2 * n))) :
    ((univ.filter fun z : DyckWordN n => prefixKey n m z = k).filter
      fun z => T ⊆ upSet n z).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro z₁ h₁ z₂ h₂
  simp only [mem_filter, mem_univ, true_and] at h₁ h₂
  by_contra hne
  obtain ⟨p₁, hp₁T, hup₁⟩ :=
    exists_insert_of_mem_clique n hT hn ((mem_clique n T z₁).mpr h₁.2)
  obtain ⟨p₂, hp₂T, hup₂⟩ :=
    exists_insert_of_mem_clique n hT hn ((mem_clique n T z₂).mpr h₂.2)
  have hp12 : p₁ ≠ p₂ := by
    intro h
    apply hne
    apply upSet_injective n
    rw [hup₁, hup₂, h]
  have hz₁p : z₁.1 p₁ = true := by
    rw [← mem_upSet, hup₁]
    exact mem_insert_self _ _
  have hrank : m < upRank n z₁ p₁ := by
    by_contra hle
    push Not at hle
    have hmem : p₁ ∈ prefixKey n m z₁ := by
      simp only [prefixKey, mem_filter, mem_univ, true_and]
      exact ⟨hz₁p, hle⟩
    rw [h₁.1, ← h₂.1] at hmem
    have h2 : z₂.1 p₁ = true := by
      simp only [prefixKey, mem_filter, mem_univ, true_and] at hmem
      exact hmem.1
    rw [← mem_upSet, hup₂, mem_insert] at h2
    rcases h2 with h | h
    · exact hp12 h
    · exact hp₁T h
  have hod := ordered_degree n z₁ p₁ hz₁p
  have herase : (upSet n z₁).erase p₁ = T := by rw [hup₁, erase_insert hp₁T]
  rw [herase] at hod
  omega

/-- The conditional variance given a key is the sum of the class spreads. -/
lemma sum_sq_sub_condAvg_eq {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) :
    ∑ x, (f x - condAvg n key f x) ^ 2
      = ∑ k ∈ univ.image key, varSum (univ.filter fun z => key z = k) f := by
  rw [UpperAssembly.sum_by_key' n key]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold varSum
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_filter] at hx
  simp only [condAvg, avgOn, hx.2]

/-- **Paper eq. (ends), left half**, from the matroid deletion inequality. -/
theorem revealLeft (hMP : MatroidPoincare.Statement) (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ n) :
    RevealLeft n m := by
  intro f
  set P := (univ : Finset (Fin (2 * n))).powersetCard (n - 1) with hP
  set K := (univ : Finset (DyckWordN n)).image (prefixKey n m) with hK
  have h2 : ∀ k ∈ K, varSum (univ.filter fun z => prefixKey n m z = k) f
      ≤ ∑ T ∈ P, varSum ((univ.filter fun z => prefixKey n m z = k).filter
          fun z => T ⊆ upSet n z) f := by
    intro k hk
    obtain ⟨x₀, -, rfl⟩ := mem_image.mp hk
    exact atom_poincare hMP m hm x₀ f
  have h3 : ∀ T ∈ P, ((m : ℝ) + 1) * ∑ k ∈ K, varSum
      ((univ.filter fun z => prefixKey n m z = k).filter fun z => T ⊆ upSet n z) f
        ≤ (cdeg n T : ℝ) * varSum (clique n T) f := by
    intro T hT
    rw [hP, mem_powersetCard] at hT
    by_cases hdeg : cdeg n T ≤ m
    · rw [Finset.sum_eq_zero (fun k _ => varSum_eq_zero_of_card_le_one _ _
        (atom_clique_card_le_one hn m T hT.2 hdeg k)), mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (varSum_nonneg _ _)
    · push Not at hdeg
      have hfil : ∀ k, (univ.filter fun z : DyckWordN n => prefixKey n m z = k).filter
          (fun z => T ⊆ upSet n z) = (clique n T).filter fun z => prefixKey n m z = k := by
        intro k
        ext z
        simp only [mem_filter, mem_univ, true_and, clique]
        tauto
      have hle : ∑ k ∈ K, varSum
          ((univ.filter fun z => prefixKey n m z = k).filter fun z => T ⊆ upSet n z) f
            ≤ varSum (clique n T) f := by
        simp only [hfil]
        exact sum_varSum_filter_le _ _ _ _
      have hmc : (m : ℝ) + 1 ≤ cdeg n T := by exact_mod_cast hdeg
      calc ((m : ℝ) + 1) * ∑ k ∈ K, varSum
            ((univ.filter fun z => prefixKey n m z = k).filter fun z => T ⊆ upSet n z) f
          ≤ ((m : ℝ) + 1) * varSum (clique n T) f :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (cdeg n T : ℝ) * varSum (clique n T) f :=
            mul_le_mul_of_nonneg_right hmc (varSum_nonneg _ _)
  rw [sum_sq_sub_condAvg_eq, dirich_eq_cliques hn f]
  calc ((m : ℝ) + 1) * ∑ k ∈ K, varSum (univ.filter fun z => prefixKey n m z = k) f
      ≤ ((m : ℝ) + 1) * ∑ k ∈ K, ∑ T ∈ P, varSum
          ((univ.filter fun z => prefixKey n m z = k).filter fun z => T ⊆ upSet n z) f :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by positivity)
    _ = ∑ T ∈ P, ((m : ℝ) + 1) * ∑ k ∈ K, varSum
          ((univ.filter fun z => prefixKey n m z = k).filter fun z => T ⊆ upSet n z) f := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ T ∈ P, (cdeg n T : ℝ) * varSum (clique n T) f := Finset.sum_le_sum h3

section Right

open Marginals UpperAssembly

/-- The Dirichlet form is invariant under reverse–complement. -/
lemma dirich_rcDyck (f : DyckWordN n → ℝ) :
    dirich n (fun x => f (rcDyck n x)) = dirich n f := by
  unfold dirich
  set G : DyckWordN n → DyckWordN n → ℝ :=
    fun u v => if Adj n u v then (f u - f v) ^ 2 / 2 else 0 with hG
  have hpt : ∀ x y, (if Adj n x y then (f (rcDyck n x) - f (rcDyck n y)) ^ 2 / 2 else 0)
      = G (rcDyck n x) (rcDyck n y) := by
    intro x y
    by_cases h : Adj n x y
    · rw [if_pos h, hG]
      simp only [if_pos ((adj_rcDyck n x y).mp h)]
    · rw [if_neg h, hG]
      simp only [if_neg (fun h' => h ((adj_rcDyck n x y).mpr h'))]
  simp only [hpt]
  exact sum_sum_rcDyck n G

/-- Conditioning on the suffix is conditioning the reverse complement on the prefix. -/
lemma condAvg_suffixKey (m : ℕ) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    condAvg n (suffixKey n m) f x
      = condAvg n (prefixKey n m) (fun y => f (rcDyck n y)) (rcDyck n x) := by
  simp only [condAvg, avgOn]
  rw [sum_filter_transport n (rcEquiv n) (suffixKey n m) (prefixKey n m) (fun y => rfl) _ f
      (fun y => f (rcDyck n y)) (fun y => by rw [rcEquiv_apply, rcDyck_rcDyck]),
    card_filter_transport n (rcEquiv n) (suffixKey n m) (prefixKey n m) (fun y => rfl)]
  rfl

/-- **Paper eq. (ends), right half** ("reversal and interchange of up- and down-steps
gives the same bound for `Y`"). -/
theorem revealRight (hMP : MatroidPoincare.Statement) (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ n) :
    RevealRight n m := by
  intro f
  have h := revealLeft hMP hn m hm (fun y => f (rcDyck n y))
  rw [dirich_rcDyck] at h
  have e : ∑ x, (f x - condAvg n (suffixKey n m) f x) ^ 2
      = ∑ x, (f (rcDyck n x) - condAvg n (prefixKey n m) (fun y => f (rcDyck n y)) x) ^ 2 := by
    rw [← sum_rcDyck n (fun x => (f (rcDyck n x)
      - condAvg n (prefixKey n m) (fun y => f (rcDyck n y)) x) ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [condAvg_suffixKey, rcDyck_rcDyck]
  rw [e]
  exact h

end Right

end GapTwelve
end DyckCert
