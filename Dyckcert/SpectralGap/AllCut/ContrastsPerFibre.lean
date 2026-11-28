import Dyckcert.SpectralGap.AllCut.AdditionFibres

/-!
# Paper eq. `(eq:allcutcontrasts)`, on a single deletion fibre

Conventions (paper Appendix A, §"The completion-fibre comparison").
* A deletion core is `T ∈ AllCut.cores n` (an `(n−1)`-set of positions); its fibre is
  `U_T = Cliques.clique n T`, with `c = |U_T|` completions.
* The completion position of `x = T + a ∈ U_T` is `a_x = AllCut.addPos n T x + 1`
  (the paper's positions are 1-indexed, Lean's `Fin (2n)` is 0-indexed), so
  `a_x ∈ {1, …, 2n}`, and listing the fibre by increasing `a_x` gives the paper's
  `a_1 < ⋯ < a_c` (`addPos` is injective on `U_T`).
* The paper's unit vector `v_j = ((c−j) e_j − ∑_{i>j} e_i)/√((c−j)(c−j+1))` is
  `helmert U_T (addPos n T) x`, indexed by the fibre element `x` with `a_x = a_j`
  (`c − j` is the number of completions to the right of `x`). For the last completion
  (`j = c`) Lean's formula gives the zero vector, so sums over all `x ∈ U_T` are the
  paper's sums over `j < c`. `P_j = v_j v_j^*`, so `⟨f, P_j f⟩ = ⟨v_j, f⟩²`.
* The cuts are `k = 0, …, ℓ = 2n`, with `U_{T,k} = {T + a : a > k} = AllCut.fibK n T k`.
* Per-fibre forms (all before dividing by `C_n`, i.e. unnormalised):
  `D_{−,T}(f) = V_{U_T}(f)`; `L_T(f) = ∑_{{x,y} ⊆ U_T} (f x − f y)²`, the clique's share of
  `⟨f, L_n f⟩` (`cliqueL`); `A^-_T(f) = ∑_{k=0}^{2n} V_{U_{T,k}}(f)`; and
  `E^-_T(f) = 2 L_T(f) − A^-_T(f)`, the fibre's share of `E^- = 2 L_n − A^-`.
-/

namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques

section Helmert

variable {β : Type*} [DecidableEq β]

/-- The Helmert contrast vector `v_x` on `G` along `key`: `v_x(z) = (m [z = x] − [z ∈ tail x])
/ √(m(m+1))`, where `tail x = {y ∈ G : key x < key y}` and `m = |tail x|`. -/
noncomputable def helmert (G : Finset β) (key : β → ℕ) (x : β) (z : β) : ℝ :=
  ((if z = x then ((tailSet G key x).card : ℝ) else 0) -
      (if z ∈ tailSet G key x then 1 else 0)) /
    Real.sqrt (((tailSet G key x).card : ℝ) * ((tailSet G key x).card + 1))

/-- `⟨v_x, g⟩ = (m g x − ∑_{tail x} g) / √(m(m+1))`. -/
lemma sum_helmert_mul (G : Finset β) (key : β → ℕ) (g : β → ℝ) {x : β} (hx : x ∈ G) :
    ∑ z ∈ G, helmert G key x z * g z
      = (((tailSet G key x).card : ℝ) * g x - ∑ z ∈ tailSet G key x, g z) /
          Real.sqrt (((tailSet G key x).card : ℝ) * ((tailSet G key x).card + 1)) := by
  unfold helmert
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', hx, if_true]
  congr 2
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (by
    unfold tailSet; exact Finset.filter_subset _ _)]

/-- **`contr` is the quadratic form of `P_x = v_x v_x^*`**: `contr G key g x = ⟨v_x, g⟩²`. -/
theorem contr_eq_sq_helmert (G : Finset β) (key : β → ℕ) (g : β → ℝ) {x : β} (hx : x ∈ G) :
    contr G key g x = (∑ z ∈ G, helmert G key x z * g z) ^ 2 := by
  rw [sum_helmert_mul G key g hx, div_pow,
    Real.sq_sqrt (by positivity)]
  unfold contr
  set m : ℝ := ((tailSet G key x).card : ℝ) with hm
  rcases eq_or_ne m 0 with h0 | h0
  · rw [h0]; simp
  · field_simp

/-- The last completion (empty tail) has the zero contrast vector: the paper's `j < c`. -/
lemma helmert_eq_zero_of_tail_empty (G : Finset β) (key : β → ℕ) {x : β}
    (h : tailSet G key x = ∅) (z : β) : helmert G key x z = 0 := by
  simp [helmert, h]

/-- The contrast vectors are centred: `∑_{z ∈ G} v_x(z) = 0`. -/
lemma sum_helmert (G : Finset β) (key : β → ℕ) {x : β} (hx : x ∈ G) :
    ∑ z ∈ G, helmert G key x z = 0 := by
  have h := sum_helmert_mul G key (fun _ => (1 : ℝ)) hx
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, sub_self, zero_div] at h
  exact h

omit [DecidableEq β] in
lemma tailSet_tailSet (G : Finset β) (key : β → ℕ) {x y : β} (hxy : key x < key y) :
    tailSet (tailSet G key x) key y = tailSet G key y := by
  ext z
  simp only [tailSet, mem_filter]
  constructor
  · rintro ⟨⟨hz, -⟩, h⟩; exact ⟨hz, h⟩
  · rintro ⟨hz, h⟩; exact ⟨⟨hz, by omega⟩, h⟩

lemma helmert_tailSet (G : Finset β) (key : β → ℕ) {x y : β} (hxy : key x < key y) :
    helmert (tailSet G key x) key y = helmert G key y := by
  funext z
  unfold helmert
  rw [tailSet_tailSet G key hxy]

omit [DecidableEq β] in
lemma mem_tailSet {G : Finset β} {key : β → ℕ} {x y : β} :
    y ∈ tailSet G key x ↔ y ∈ G ∧ key x < key y := by
  simp [tailSet]

/-- `⟨v_x, v_y⟩ = 0` when `key x < key y`. -/
lemma helmert_orth_of_lt (G : Finset β) (key : β → ℕ) {x y : β} (hx : x ∈ G) (hy : y ∈ G)
    (hxy : key x < key y) : ∑ z ∈ G, helmert G key x z * helmert G key y z = 0 := by
  rw [sum_helmert_mul G key _ hx]
  have h1 : helmert G key y x = 0 := by
    have hxt : x ∉ tailSet G key y := fun h => by
      have := (mem_tailSet.1 h).2; omega
    have hne : x ≠ y := fun h => by rw [h] at hxy; exact lt_irrefl _ hxy
    simp [helmert, hxt, hne]
  have h2 : ∑ z ∈ tailSet G key x, helmert G key y z = 0 := by
    rw [← helmert_tailSet G key hxy]
    exact sum_helmert _ key (mem_tailSet.2 ⟨hy, hxy⟩)
  rw [h1, h2]
  simp

/-- **The contrast vectors are orthonormal**: for `x, y` in `G` with nonempty tails (the paper's
`j < c`) and `key` injective on `G`, `⟨v_x, v_y⟩ = [x = y]`. -/
theorem helmert_orthonormal (G : Finset β) (key : β → ℕ) (hinj : Set.InjOn key G)
    {x y : β} (hx : x ∈ G) (hy : y ∈ G) (hxne : (tailSet G key x).Nonempty) :
    ∑ z ∈ G, helmert G key x z * helmert G key y z = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, sum_helmert_mul G key _ hx]
    have hxt : x ∉ tailSet G key x := fun h => lt_irrefl _ (mem_tailSet.1 h).2
    set m : ℝ := ((tailSet G key x).card : ℝ) with hm
    have hm0 : 0 < m := by rw [hm]; exact_mod_cast hxne.card_pos
    have hs : Real.sqrt (m * (m + 1)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hs2 : Real.sqrt (m * (m + 1)) ^ 2 = m * (m + 1) := Real.sq_sqrt (by positivity)
    have hself : helmert G key x x = m / Real.sqrt (m * (m + 1)) := by
      simp [helmert, hxt, hm]
    have htail : ∑ z ∈ tailSet G key x, helmert G key x z
        = -(m / Real.sqrt (m * (m + 1))) := by
      have : ∀ z ∈ tailSet G key x, helmert G key x z = -(1 / Real.sqrt (m * (m + 1))) := by
        intro z hz
        have hzx : z ≠ x := fun h => hxt (h ▸ hz)
        simp [helmert, hz, hzx, hm, neg_div]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, ← hm]
      ring
    rw [hself, htail]
    field_simp
    rw [hs2]
    ring
  · rw [if_neg hxy]
    rcases lt_trichotomy (key x) (key y) with h | h | h
    · exact helmert_orth_of_lt G key hx hy h
    · exact absurd (hinj hx hy h) hxy
    · rw [Finset.sum_congr rfl fun z _ => mul_comm _ _]
      exact helmert_orth_of_lt G key hy hx h

omit [DecidableEq β] in
/-- Exactly one element of `G` (the last one) has an empty tail, so there are `|G| − 1`
contrast vectors with nonempty tail: the paper's `v_j`, `j < c`. -/
theorem card_filter_tail_nonempty (G : Finset β) (key : β → ℕ) (hinj : Set.InjOn key G)
    (hne : G.Nonempty) :
    (G.filter fun x => (tailSet G key x).Nonempty).card + 1 = G.card := by
  classical
  obtain ⟨a, ha, hmax⟩ := G.exists_max_image key hne
  have hf : (G.filter fun x => (tailSet G key x).Nonempty) = G.erase a := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hx, y, hy⟩
      refine ⟨fun h => ?_, hx⟩
      subst h
      have := (mem_tailSet.1 hy)
      exact absurd (hmax y this.1) (not_le.2 this.2)
    · rintro ⟨hxa, hx⟩
      refine ⟨hx, a, mem_tailSet.2 ⟨ha, ?_⟩⟩
      exact lt_of_le_of_ne (hmax x hx) fun h => hxa (hinj hx ha h)
  rw [hf, Finset.card_erase_of_mem ha]
  have := Finset.card_pos.2 hne
  omega

end Helmert

section Fibre

variable (n : ℕ)

/-- The completion position `a_x = addPos + 1 ∈ {1, …, 2n}` (1-indexed, as in the paper). -/
def compPos (T : Finset (Fin (2 * n))) (x : DyckWordN n) : ℕ := addPos n T x + 1

/-- `⟨f, P_x f⟩ = ⟨v_x, f⟩²` on the fibre `U_T`. -/
noncomputable def contrSq (T : Finset (Fin (2 * n))) (f : DyckWordN n → ℝ)
    (x : DyckWordN n) : ℝ :=
  (∑ z ∈ clique n T, helmert (clique n T) (addPos n T) x z * f z) ^ 2

/-- `L_T(f) = ∑_{{x,y} ⊆ U_T} (f x − f y)²`, the share of the fibre in `⟨f, L_n f⟩`. -/
noncomputable def cliqueL (T : Finset (Fin (2 * n))) (f : DyckWordN n → ℝ) : ℝ :=
  (∑ x ∈ clique n T, ∑ y ∈ clique n T, (f x - f y) ^ 2) / 2

/-- `A^-_T(f) = ∑_{k=0}^{2n} V_{U_{T,k}}(f)`. -/
noncomputable def AminusT (T : Finset (Fin (2 * n))) (f : DyckWordN n → ℝ) : ℝ :=
  ∑ k ∈ range (2 * n + 1), varSum (fibK n T k) f

/-- `E^-_T(f) = 2 L_T(f) − A^-_T(f)`. -/
noncomputable def EminusT (T : Finset (Fin (2 * n))) (f : DyckWordN n → ℝ) : ℝ :=
  2 * cliqueL n T f - AminusT n T f

/-- **Paper eq. `(eq:allcutcontrasts)`, on one deletion fibre.** For `n ≥ 1`, every deletion
core `T` and every `f`, with `c = |U_T|`:
* `D_{−,T}(f) = V_{U_T}(f) = ∑_{j<c} ⟨f, P_j f⟩`;
* `L_T(f) = c · ∑_{j<c} ⟨f, P_j f⟩` ("the full clique contributes `c` to each contrast");
* `A^-_T(f) = ∑_{j<c} a_j ⟨f, P_j f⟩` (the `j`-th contrast is present for the `a_j` cuts
  `k < a_j`);
* `E^-_T(f) = ∑_{j<c} (2c − a_j) ⟨f, P_j f⟩`;
* and `1 ≤ a_j ≤ 2n`, the `a_j` being distinct. -/
theorem eq_allcutcontrasts (hn : 1 ≤ n) (T : Finset (Fin (2 * n))) (hT : T ∈ cores n)
    (f : DyckWordN n → ℝ) :
    varSum (clique n T) f = ∑ x ∈ clique n T, contrSq n T f x ∧
    cliqueL n T f = ((clique n T).card : ℝ) * ∑ x ∈ clique n T, contrSq n T f x ∧
    AminusT n T f = ∑ x ∈ clique n T, (compPos n T x : ℝ) * contrSq n T f x ∧
    EminusT n T f = ∑ x ∈ clique n T,
        (2 * ((clique n T).card : ℝ) - (compPos n T x : ℝ)) * contrSq n T f x ∧
    (∀ x ∈ clique n T, 1 ≤ compPos n T x ∧ compPos n T x ≤ 2 * n) ∧
    Set.InjOn (compPos n T) (clique n T : Set (DyckWordN n)) := by
  have hcard : T.card = n - 1 := by simpa [cores, mem_powersetCard] using hT
  have hinj := addPos_injOn hcard hn
  have hc : ∀ x ∈ clique n T, contr (clique n T) (addPos n T) f x = contrSq n T f x :=
    fun x hx => contr_eq_sq_helmert _ _ f hx
  have hV : varSum (clique n T) f = ∑ x ∈ clique n T, contrSq n T f x := by
    rw [varSum_eq_sum_contr (addPos n T) f (clique n T) hinj]
    exact Finset.sum_congr rfl hc
  have hA : AminusT n T f = ∑ x ∈ clique n T, (compPos n T x : ℝ) * contrSq n T f x := by
    unfold AminusT fibK
    rw [sum_cuts_varSum (addPos n T) f (clique n T) hinj (2 * n)
      (fun x hx => (addPos_lt hcard hn hx).le)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hc x hx, compPos]
    push_cast
    ring
  have hL : cliqueL n T f = ((clique n T).card : ℝ) * ∑ x ∈ clique n T, contrSq n T f x := by
    rw [cliqueL, ← card_mul_varSum, hV]
  refine ⟨hV, hL, hA, ?_, ?_, ?_⟩
  · rw [EminusT, hL, hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  · intro x hx
    exact ⟨Nat.le_add_left 1 _, addPos_lt hcard hn hx⟩
  · intro x hx y hy hxy
    exact hinj hx hy (by simpa [compPos] using hxy)

/-- **The per-fibre forms add up to the global ones**: `∑_T D_{−,T} = D_-`,
`∑_T L_T = L_n`, `∑_T A^-_T = A^-` and `∑_T E^-_T = E^- = 2L_n − A^-` (all times `C_n`). -/
theorem sum_fibre_forms (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    ∑ T ∈ cores n, varSum (clique n T) f = Dminus n f ∧
    ∑ T ∈ cores n, cliqueL n T f = dirich n f ∧
    ∑ T ∈ cores n, AminusT n T f = Aminus n f ∧
    ∑ T ∈ cores n, EminusT n T f = EminusForm n f := by
  have hL : ∑ T ∈ cores n, cliqueL n T f = dirich n f := by
    rw [dirich_eq_sum_cliques hn]
    exact Finset.sum_congr rfl fun T _ => by rw [cliqueL, card_mul_varSum]
  have hA : ∑ T ∈ cores n, AminusT n T f = Aminus n f := by
    unfold AminusT Aminus
    exact Finset.sum_comm
  refine ⟨rfl, hL, hA, ?_⟩
  unfold EminusT EminusForm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hL, hA]

/-- **The `v_j` on a deletion fibre** (paper, the sentence before `(eq:allcutcontrasts)`): the
`c − 1` vectors `v_x`, `x ∈ U_T` with a completion to its right, are orthonormal and centred;
hence they form an orthonormal basis of the centred functions on `U_T`. -/
theorem fibre_helmert_basis (hn : 1 ≤ n) (T : Finset (Fin (2 * n))) (hT : T ∈ cores n) :
    (∀ x ∈ clique n T, ∀ y ∈ clique n T, (tailSet (clique n T) (addPos n T) x).Nonempty →
      ∑ z ∈ clique n T, helmert (clique n T) (addPos n T) x z *
        helmert (clique n T) (addPos n T) y z = if x = y then 1 else 0) ∧
    (∀ x ∈ clique n T, ∑ z ∈ clique n T, helmert (clique n T) (addPos n T) x z = 0) ∧
    ((clique n T).Nonempty →
      ((clique n T).filter fun x => (tailSet (clique n T) (addPos n T) x).Nonempty).card + 1
        = (clique n T).card) := by
  have hcard : T.card = n - 1 := by simpa [cores, mem_powersetCard] using hT
  have hinj := addPos_injOn hcard hn
  exact ⟨fun x hx y hy hne => helmert_orthonormal _ _ hinj hx hy hne,
    fun x hx => sum_helmert _ _ hx, card_filter_tail_nonempty _ _ hinj⟩

end Fibre

end AllCut
end DyckCert
