/-
Standalone statements of five displayed equations of the paper that are
otherwise proved only as internal `have` steps inside larger proofs:

* `eq:presum`   (§`sec:oneside`, Prop. `prop:oneside`, step 2) — `presum`;
* `eq:twosided` (§`sec:bothends`)                             — `twosided`;
* `eq:DV`       (§`sec:mlsi`, Lemma `lem:twoended`)           — `dv_bound`;
* `eq:Rlower`   (§`sec:mlsi`)                                 — `Rlower`;
* `eq:T1`       (§`sec:mixing`, entropy decay)                — `T1_of_CGM`.

The only external hypothesis anywhere is the paper's one cited assumption,
the Cryan–Guo–Mousa entropy contraction `OneSided.CGMContraction`, and it is
taken only where the paper's argument uses it (`presum`, `twosided`,
`T1_of_CGM`).  The arguments are copied from the internal steps
(`hstep1` in `OneSided.level_bound`, `hsum`/`hTlow` in
`UpperAssembly.defective_MLSI_core`, `hBx`/`hBy` in
`twoEnded_entropy_bound`) or are the one-line compositions indicated there.

Notation: `H(f) = ent n f`, `D_n(f) = diss n f`, `M = |D_n|`,
`R^U_s(f) = entCond n (prefixKey n s) f`, `R^D_s(f) = entCond n (suffixKey n s) f`,
`H_X = ent n (condAvg n (prefixKey n m) f)`, `H_Y = ent n (condAvg n (suffixKey n m) f)`,
`H = bdyHeight n m x`, `K = bdyHeight n m (rcWord n x)`, `m = ⌊n/8⌋`.
-/
import Dyckcert.TowardsUpperBound.OneSided
import Dyckcert.UpperBound.MLSIClean
import Dyckcert.UpperBound.PointMass.FirstHit

namespace DyckCert
namespace PaperSteps

open Finset TwoEnded Marginals Cliques OneSided UpperAssembly

/-! ## `eq:presum` -/

/-- The completion fiber `C_A(J)` of Step 2 of the proof of Proposition
`prop:oneside`: the words of the prefix atom `A = {z : prefixKey n s z = k}`
(`k` = the first `s` up-step positions) whose up-step set contains the facet
`J`.  Here the facet is written as the global facet `I = k ∪ J` (Step 3 of that
proof); since every word of `A` contains `k`,
`{z ∈ A : k ∪ J ⊆ upSet z} = {z ∈ A : J ⊆ upSet z}`. -/
def atomFiber (n s : ℕ) (k J : Finset (Fin (2 * n))) : Finset (DyckWordN n) :=
  univ.filter fun z : DyckWordN n => prefixKey n s z = k ∧ J ⊆ upSet n z

/-- The facets of the minor left by conditioning on the atom with prefix
up-steps `k`, written as global facets: the `(n-1)`-subsets of positions that
contain `k`, i.e. `k ∪ J` with `J` an `(n-s-1)`-set of non-prefix positions.
(Sets `J` meeting the rejected prefix positions have empty fiber and
contribute `0`.) -/
def atomFacets (n : ℕ) (k : Finset (Fin (2 * n))) : Finset (Finset (Fin (2 * n))) :=
  ((univ : Finset (Fin (2 * n))).powersetCard (n - 1)).filter fun I => k ⊆ I

/-- Reindexing the tail deletions of one word `x` by the facets of its atom:
`e ↦ (upSet x).erase e` is a bijection from the up-steps of `x` of rank `> s`
onto the facets of the atom of `x` whose fiber contains `x`. -/
lemma tail_reindex_atom (n s : ℕ) (hn : 1 ≤ n) (x : DyckWordN n)
    (G : Finset (Fin (2 * n)) → ℝ) :
    ∑ e ∈ (upSet n x).filter (fun e => s < upRank n x e), G ((upSet n x).erase e)
      = ∑ I ∈ atomFacets n (prefixKey n s x),
          if x ∈ atomFiber n s (prefixKey n s x) I then G I else 0 := by
  rw [← Finset.sum_filter]
  have hset : (atomFacets n (prefixKey n s x)).filter
        (fun I => x ∈ atomFiber n s (prefixKey n s x) I)
      = ((upSet n x).filter (fun e => s < upRank n x e)).image
          (fun e => (upSet n x).erase e) := by
    ext I
    simp only [atomFacets, atomFiber, mem_filter, Finset.mem_powersetCard,
      Finset.mem_image, subset_univ, true_and, mem_univ]
    constructor
    · rintro ⟨⟨hIcard, hkI⟩, hIx⟩
      obtain ⟨a, haI, haup⟩ := exists_insert_of_mem_clique n hIcard hn
        ((mem_clique n I x).mpr hIx)
      have hax : a ∈ upSet n x := by
        rw [haup]
        exact Finset.mem_insert_self a _
      have hrank : s < upRank n x a := by
        by_contra hcon
        apply haI
        apply hkI
        simp only [prefixKey, mem_filter, mem_univ, true_and]
        exact ⟨(mem_upSet n x a).mp hax, not_lt.mp hcon⟩
      refine ⟨a, ⟨hax, hrank⟩, ?_⟩
      rw [haup, Finset.erase_insert haI]
    · rintro ⟨e, ⟨he, hrank⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, fun q hq => Finset.mem_of_mem_erase hq⟩
      · rw [Finset.card_erase_of_mem he, card_upSet]
      · intro p hp
        simp only [prefixKey, mem_filter, mem_univ, true_and] at hp
        refine Finset.mem_erase.mpr ⟨?_, (mem_upSet n x p).mpr hp.1⟩
        rintro rfl
        omega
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

/-- Summing the tail deletions over an atom: each fiber `C_A(J)` is counted
once for each of its `d_A(J) = |C_A(J)|` elements. -/
lemma atom_sum_reindex (n s : ℕ) (hn : 1 ≤ n) (k : Finset (Fin (2 * n)))
    (G : Finset (Fin (2 * n)) → ℝ) :
    ∑ x ∈ univ.filter (fun z : DyckWordN n => prefixKey n s z = k),
        ∑ e ∈ (upSet n x).filter (fun e => s < upRank n x e), G ((upSet n x).erase e)
      = ∑ I ∈ atomFacets n k, ((atomFiber n s k I).card : ℝ) * G I := by
  have h1 : ∀ x ∈ univ.filter (fun z : DyckWordN n => prefixKey n s z = k),
      ∑ e ∈ (upSet n x).filter (fun e => s < upRank n x e), G ((upSet n x).erase e)
        = ∑ I ∈ atomFacets n k, if x ∈ atomFiber n s k I then G I else 0 := by
    intro x hx
    rw [mem_filter] at hx
    rw [tail_reindex_atom n s hn x G, hx.2]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have hsub : atomFiber n s k I ⊆ univ.filter (fun z : DyckWordN n => prefixKey n s z = k) := by
    intro z hz
    simp only [atomFiber, mem_filter, mem_univ, true_and] at hz ⊢
    exact hz.1
  rw [Finset.inter_eq_right.mpr hsub]

/-- **Paper eq. (atomineq), multiplied by `|A|`**: the CGM contraction inside
one prefix atom `A`, in the paper's facet-summed form
`|A| · Ent_A(f) ≤ ∑_J d_A(J) · Ent_{C_A(J)}(f)`. -/
lemma atom_presum (hCGM : CGMContraction) (n s : ℕ) (hn : 1 ≤ n) (hs : s ≤ n)
    (x₀ : DyckWordN n) (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    ((univ.filter fun z : DyckWordN n => prefixKey n s z = prefixKey n s x₀).card : ℝ)
        * entOn n (univ.filter fun z : DyckWordN n => prefixKey n s z = prefixKey n s x₀) f
      ≤ ∑ J ∈ atomFacets n (prefixKey n s x₀),
          ((atomFiber n s (prefixKey n s x₀) J).card : ℝ)
            * entOn n (atomFiber n s (prefixKey n s x₀) J) f := by
  refine le_trans (atom_cgm hCGM n s hs x₀ f hf) (le_of_eq ?_)
  rw [← atom_sum_reindex n s hn (prefixKey n s x₀)
    (fun I => entOn n (atomFiber n s (prefixKey n s x₀) I) f)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_filter] at hx
  rw [← Finset.sum_filter_add_sum_filter_not (upSet n x) (fun e => s < upRank n x e)]
  have hzero : ∑ e ∈ (upSet n x).filter (fun e => ¬ s < upRank n x e),
      entOn n (univ.filter (fun z : DyckWordN n =>
        prefixKey n s z = prefixKey n s x₀ ∧
          (upSet n x).erase e ⊆ upSet n z)) f = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    rw [mem_filter] at he
    have hee := (mem_upSet n x e).mp he.1
    have hearly : upRank n x e ≤ s := not_lt.mp he.2
    have hpk : univ.filter (fun z : DyckWordN n =>
          prefixKey n s z = prefixKey n s x₀ ∧ (upSet n x).erase e ⊆ upSet n z)
        = univ.filter (fun z : DyckWordN n =>
          prefixKey n s z = prefixKey n s x ∧ (upSet n x).erase e ⊆ upSet n z) := by
      apply Finset.filter_congr
      intro z _
      rw [hx.2]
    rw [hpk, atom_fiber_eq_singleton n s x e hee hearly, entOn_singleton]
  rw [hzero, add_zero]
  rfl

/-- **Paper eq. `eq:presum`** (§`sec:oneside`, Proposition `prop:oneside`, step 2), assuming
only the cited CGM contraction: for `0 ≤ s ≤ n` and every strictly positive
`f`,
`R^U_s(f) ≤ (1/M) ∑_A ∑_J d_A(J) · Ent_{C_A(J)}(f)`,
where `A` runs over the atoms of `F^U_s` (indexed by their prefix up-step set
`k ∈ prefixKey n s '' D_n`), `J` over the facets of the minor of `A` (written
as global facets `k ∪ J`, `atomFacets`), `C_A(J) = atomFiber n s k J` and
`d_A(J) = |C_A(J)|`.  (The development's `level_bound` is the reindexed form
`eq:reindexed`.) -/
theorem presum (hCGM : CGMContraction) (n s : ℕ) (hn : 1 ≤ n) (hs : s ≤ n)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    entCond n (prefixKey n s) f
      ≤ 1 / (Fintype.card (DyckWordN n) : ℝ) *
          ∑ k ∈ univ.image (prefixKey n s), ∑ J ∈ atomFacets n k,
            ((atomFiber n s k J).card : ℝ) * entOn n (atomFiber n s k J) f := by
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    have hpos : 0 < Fintype.card (DyckWordN n) :=
      Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
    exact_mod_cast hpos
  have hscaled : (Fintype.card (DyckWordN n) : ℝ) * entCond n (prefixKey n s) f
      ≤ ∑ k ∈ univ.image (prefixKey n s), ∑ J ∈ atomFacets n k,
          ((atomFiber n s k J).card : ℝ) * entOn n (atomFiber n s k J) f := by
    rw [entCond_scaled]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hk
    exact atom_presum hCGM n s hn hs x₀ f hf
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hM]
  linarith [hscaled]

/-! ## `eq:twosided` -/

/-- **Paper eq. `eq:twosided`** (§`sec:bothends`), assuming only the cited CGM contraction:
for `n ≥ 16`, `m = ⌊n/8⌋` and every strictly positive `f`,
`2 D_n(f) ≥ (m+1) (R^U_m(f) + R^D_m(f))`.
(Internal step `hsum` of `UpperAssembly.defective_MLSI_core`: monotonicity of
`s ↦ R_s` plus the two one-sided factorizations `eq:oneside`, `eq:onesideD`.) -/
theorem twosided (hCGM : CGMContraction) (n : ℕ) (hn : 16 ≤ n)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    (((n / 8 : ℕ) : ℝ) + 1)
        * (entCond n (prefixKey n (n / 8)) f + entCond n (suffixKey n (n / 8)) f)
      ≤ 2 * diss n f := by
  have hfac := cgmFactorization_of_abstract hCGM n
  set m := n / 8 with hmdef
  have hmn : m < n := by omega
  have hmle : m ≤ n := by omega
  have hU : ((m : ℝ) + 1) * entCond n (prefixKey n m) f ≤ diss n f := by
    refine le_trans (card_mul_le_sum_entCond n m hmn (fun s => prefixKey n s) f hf ?_)
      (hfac f hf)
    intro s hs
    exact entCond_mono n (prefixKey n s) (prefixKey n m)
      (fun x y h => prefixKey_refine n hs hmle x y h) f hf
  have hD : ((m : ℝ) + 1) * entCond n (suffixKey n m) f ≤ diss n f := by
    refine le_trans (card_mul_le_sum_entCond n m hmn (fun s => suffixKey n s) f hf ?_)
      (oneSided_factorization_right_of n hfac f hf)
    intro s hs
    exact entCond_mono n (suffixKey n s) (suffixKey n m)
      (fun x y h => suffixKey_refine n hs hmle x y h) f hf
  rw [mul_add]
  linarith [hU, hD]

/-! ## `eq:DV` -/

/-- **Paper eq. `eq:DV`** (§`sec:mlsi`, proof of Lemma `lem:twoended`; no assumption):
for `n ≥ 16`, `m = ⌊n/8⌋` and every strictly positive density `f`
(`μ = fπ`),
`E_{μ_X}[H²/n] ≤ H_X + C log(en)` and `E_{μ_Y}[K²/n] ≤ H_Y + C log(en)`,
with `C = 8`.  Here `H = bdyHeight n m x` is `X`-measurable and
`K = bdyHeight n m (rcWord x)` is `Y`-measurable, so
`E_{μ_X}[H²/n] = E_μ[H²/n] = avgOn univ (f · H²/n)`.
(Donsker–Varadhan `dv_marginal` with `φ = H²/n`, plus Lemma `lem:height`
`log_bdyExpMoment_le`; inline steps `hBx`/`hBy` of `twoEnded_entropy_bound`.) -/
theorem dv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 16 ≤ n → ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      avgOn n univ (fun x => f x * ((bdyHeight n (n / 8) x.1 : ℝ) ^ 2 / n))
          ≤ ent n (condAvg n (prefixKey n (n / 8)) f) + C * Real.log (Real.exp 1 * n) ∧
        avgOn n univ (fun x => f x * ((bdyHeight n (n / 8) (rcWord n x.1) : ℝ) ^ 2 / n))
          ≤ ent n (condAvg n (suffixKey n (n / 8)) f) + C * Real.log (Real.exp 1 * n) := by
  refine ⟨8, by norm_num, ?_⟩
  intro n hn f hf hnorm
  set m := n / 8 with hmdef
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have h8 : 8 * m ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hφ : ∀ x y : DyckWordN n, prefixKey n m x = prefixKey n m y →
      ((bdyHeight n m x.1 : ℝ) ^ 2 / n) = ((bdyHeight n m y.1 : ℝ) ^ 2 / n) := by
    intro x y h
    rw [bdyHeight_congr_prefixKey n m x y hmn h]
  have hψ : ∀ x y : DyckWordN n, suffixKey n m x = suffixKey n m y →
      ((bdyHeight n m (rcWord n x.1) : ℝ) ^ 2 / n)
        = ((bdyHeight n m (rcWord n y.1) : ℝ) ^ 2 / n) := by
    intro x y h
    rw [bdyHeight_congr_suffixKey n m x y hmn h]
  have hBx : Real.log (avgOn n univ (fun x : DyckWordN n =>
      Real.exp ((bdyHeight n m x.1 : ℝ) ^ 2 / n)))
        ≤ 8 * Real.log (Real.exp 1 * n) := by
    rw [avgOn_exp_bdyHeight]
    exact log_bdyExpMoment_le n m hn1 hm1 h8
  have hBy : Real.log (avgOn n univ (fun x : DyckWordN n =>
      Real.exp ((bdyHeight n m (rcWord n x.1) : ℝ) ^ 2 / n)))
        ≤ 8 * Real.log (Real.exp 1 * n) := by
    rw [avgOn_exp_bdyHeight_rc]
    exact log_bdyExpMoment_le n m hn1 hm1 h8
  have hDVx := dv_marginal n (prefixKey n m) f
    (fun x => ((bdyHeight n m x.1 : ℝ) ^ 2 / n)) hf hnorm hφ
  have hDVy := dv_marginal n (suffixKey n m) f
    (fun x => ((bdyHeight n m (rcWord n x.1) : ℝ) ^ 2 / n)) hf hnorm hψ
  exact ⟨by linarith [hDVx, hBx], by linarith [hDVy, hBy]⟩

/-! ## `eq:Rlower` -/

/-- **Paper eq. `eq:Rlower`** (§`sec:mlsi`; no assumption): for `n ≥ 16`, `m = ⌊n/8⌋`
and every strictly positive density `f`,
`R^U_m(f) + R^D_m(f) ≥ H(f)/2 − C log(en)`.
(Chain rule `entCond_eq_sub`, i.e. eq. `eq:RHrel`, plus the two-ended
entropy bound `twoEnded_entropy_bound`; inline step `hTlow` of
`UpperAssembly.defective_MLSI_core`.) -/
theorem Rlower :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 16 ≤ n → ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      ent n f / 2 - C * Real.log (Real.exp 1 * n)
        ≤ entCond n (prefixKey n (n / 8)) f + entCond n (suffixKey n (n / 8)) f := by
  obtain ⟨C, hC, hte⟩ := twoEnded_entropy_bound
  refine ⟨C, hC, ?_⟩
  intro n hn f hf hnorm
  have h := hte n hn f hf hnorm
  rw [entCond_eq_sub, entCond_eq_sub]
  linarith [h]

/-! ## `eq:T1` -/

open PointMass SectionTwelve SectionTwelveAssembly in
/-- **Paper eq. `eq:T1`** (§`sec:mixing`), assuming only the cited CGM contraction: there
are absolute constants `A, C > 0` such that for every `n ≥ 1` and every
starting point `x₀`, the evolution `f_t = contDens n δ_{x₀} t` from the point
mass has first hitting time `T₁ = inf{t ≥ 0 : H(f_t) ≤ A log(en)}`
(`firstHit`) with `T₁ ≤ C n log(en)`; moreover `T₁ ≥ 0`, the level is attained
at `T₁`, and `H(f_t) > A log(en)` for `0 ≤ t < T₁`.  Here `A = 32 C₁ + 1`
with `C₁` the constant of the defective MLSI, and `C = 64`.
(Composition of `MLSIClean.defective_MLSI_all ∘ cgmFactorization_of_abstract`
with `PointMass.firstHit_delta_le`.) -/
theorem T1_of_CGM (hCGM : CGMContraction) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x₀ : DyckWordN n,
      0 ≤ firstHit n (deltaR n x₀) (A * Real.log (Real.exp 1 * n)) ∧
      firstHit n (deltaR n x₀) (A * Real.log (Real.exp 1 * n))
          ≤ C * n * Real.log (Real.exp 1 * n) ∧
      ent n (contDens n (deltaR n x₀)
          (firstHit n (deltaR n x₀) (A * Real.log (Real.exp 1 * n))))
          ≤ A * Real.log (Real.exp 1 * n) ∧
      ∀ t, 0 ≤ t → t < firstHit n (deltaR n x₀) (A * Real.log (Real.exp 1 * n)) →
        A * Real.log (Real.exp 1 * n) < ent n (contDens n (deltaR n x₀) t) := by
  obtain ⟨C₁, hC₁, hmlsi⟩ :=
    MLSIClean.defective_MLSI_all (cgmFactorization_of_abstract hCGM)
  refine ⟨32 * C₁ + 1, 64, by linarith, by norm_num, ?_⟩
  intro n hn x₀
  exact firstHit_delta_le n hn C₁ (hmlsi n) x₀

open PointMass SectionTwelve SectionTwelveAssembly in
/-- **Paper eq. (T1), for every sufficiently large level constant** (the
paper's "for a sufficiently large absolute constant `A`"), assuming only the
cited CGM contraction: there are absolute `A₀, C > 0` such that for EVERY
`A ≥ A₀`, every `n ≥ 1` and every `x₀`, the first hitting time `T₁` of
`{H(f_t) ≤ A log(en)}` from `δ_{x₀}` satisfies `T₁ ≤ C n log(en)`, with the
level attained at `T₁` and not before. -/
theorem T1_of_CGM_all (hCGM : CGMContraction) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧ ∀ A : ℝ, A₀ ≤ A → ∀ n : ℕ, 1 ≤ n → ∀ x₀ : DyckWordN n,
      0 ≤ firstHit n (deltaR n x₀) (A * Real.log (Real.exp 1 * n)) ∧
      firstHit n (deltaR n x₀) (A * Real.log (Real.exp 1 * n))
          ≤ C * n * Real.log (Real.exp 1 * n) ∧
      ent n (contDens n (deltaR n x₀)
          (firstHit n (deltaR n x₀) (A * Real.log (Real.exp 1 * n))))
          ≤ A * Real.log (Real.exp 1 * n) ∧
      ∀ t, 0 ≤ t → t < firstHit n (deltaR n x₀) (A * Real.log (Real.exp 1 * n)) →
        A * Real.log (Real.exp 1 * n) < ent n (contDens n (deltaR n x₀) t) := by
  obtain ⟨A₀, C, hA₀, hC, hT⟩ := T1_of_CGM hCGM
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro A hA n hn x₀
  obtain ⟨h0, hle, hat, -⟩ := hT n hn x₀
  have hL : A₀ * Real.log (Real.exp 1 * n) ≤ A * Real.log (Real.exp 1 * n) :=
    mul_le_mul_of_nonneg_right hA (MLSIClean.log_en_nonneg n)
  have hreach := le_trans hat hL
  obtain ⟨h0', hat', hbefore', hmin'⟩ :=
    firstHit_spec n hn (deltaR n x₀) (deltaR_sum n x₀) (A * Real.log (Real.exp 1 * n))
      ⟨_, h0, hreach⟩
  exact ⟨h0', le_trans (hmin' _ h0 hreach) hle, hat', hbefore'⟩

end PaperSteps
end DyckCert
