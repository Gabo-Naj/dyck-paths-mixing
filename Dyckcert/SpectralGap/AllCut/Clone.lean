/-
**Lemma `allcutclone`** (deletion
half), `E^- ⪰ (10/3) D_-` on the clone-invariant sector.

Per core `T` with `c = |U_T|` completions, ordered by added position `a`
(0-indexed), eq. `allcutcontrasts` reads
`E^-_T − (10/3) D_{-,T} = ∑_x (2c − 13/3 − a_x) · contr_x =: Δ_T`
(0-indexed positions: the paper's `2c − a_j` is `2c − 1 − a` here).
The coefficient is `≥ 2/3` except at `a = 2c−4` (coefficient `−1/3`) and at
the last block `a ∈ {2c−3, 2c−2}`, whose contrasts vanish by clone invariance.
The deficit at `a = 2c−4` is paid either inside the fibre (two vacancies in
the previous block) or by the partner core `τ T` (one vacancy).
-/
import Dyckcert.SpectralGap.AllCut.CloneAux
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques Marginals

variable {n : ℕ}

/-- A clone transposition fixing every element of `T` fixes `T`. -/
lemma image_clonePos_eq_self (j : Fin n) {T : Finset (Fin (2 * n))}
    (h : ∀ i ∈ T, clonePos n j i = i) : T.image (clonePos n j) = T := by
  ext i
  rw [mem_image_clonePos]
  constructor
  · intro hi
    have := h _ hi
    rw [clonePos_apply_self] at this
    rw [this]; exact hi
  · intro hi; rwa [h i hi]

lemma clonePos_of_ne (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) (i : Fin (2 * n))
    (h1 : (i : ℕ) ≠ 2 * j + 1) (h2 : (i : ℕ) ≠ 2 * j + 2) : clonePos n j i = i := by
  rw [clonePos_of_lt j hj]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))

lemma clonePos_left (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) :
    clonePos n j ⟨2 * j + 1, by omega⟩ = ⟨2 * j + 2, hj⟩ := by
  rw [clonePos_of_lt j hj]; exact Equiv.swap_apply_left _ _

lemma clonePos_right (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) :
    clonePos n j ⟨2 * j + 2, hj⟩ = ⟨2 * j + 1, by omega⟩ := by
  rw [clonePos_of_lt j hj]; exact Equiv.swap_apply_right _ _

/-! ## The tail of a deletion fibre -/

/-- Consequences of `fibre_structure` in terms of `c = |U_T| ≥ 2`. -/
theorem tail_facts {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    (hc : 2 ≤ (clique n T).card) :
    (∀ x ∈ clique n T, addPos n T x + 2 ≤ 2 * (clique n T).card) ∧
    (∀ x ∈ clique n T, 1 ≤ addPos n T x) ∧
    (∀ p : Fin (2 * n), p ∉ T → (p : ℕ) + 2 ≤ 2 * (clique n T).card →
      ∃ x ∈ clique n T, addPos n T x = p) ∧
    (∀ p : Fin (2 * n), ((p : ℕ) + 2 = 2 * (clique n T).card ∨
      (p : ℕ) + 3 = 2 * (clique n T).card) → p ∉ T) ∧
    (clique n T).card ≤ n := by
  have hne : (clique n T).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s, hs2n, hsc, hP1, hP2, hP5, hP6⟩ := fibre_structure hT hn hne
  refine ⟨fun x hx => by have := hP1 x hx; omega, fun x hx => ?_,
    fun p hp hp2 => hP2 p hp (by omega), fun p hp => hP5 p (by omega), by omega⟩
  obtain ⟨a, haT, -, hpa⟩ := mem_clique_decomp hT hn hx
  rw [hpa]
  by_contra h0
  exact haT (hP6 hc a (by omega))

/-- The clone swap moves a completion of `T` to a completion of `τ_j T`. -/
lemma key_cloneMap {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    (j : Fin n) {x : DyckWordN n} (hx : x ∈ clique n T) :
    cloneMap n j x ∈ clique n (T.image (clonePos n j)) ∧
      addPos n (T.image (clonePos n j)) (cloneMap n j x)
        = (clonePos n j ⟨addPos n T x, addPos_lt hT hn hx⟩ : ℕ) := by
  obtain ⟨a, haT, hax, hpa⟩ := mem_clique_decomp hT hn hx
  have ha' : (⟨addPos n T x, addPos_lt hT hn hx⟩ : Fin (2 * n)) = a := Fin.ext hpa
  rw [ha']
  obtain ⟨hna, hup⟩ := cloneMap_mem_clique j haT hax
  refine ⟨?_, addPos_of_insert hna hup⟩
  rw [mem_clique, hup]
  exact subset_insert _ _

/-- Inside one fibre, the two completions in a vacant clone block carry the
same value of a clone-invariant `f`. -/
lemma swap_in_fibre {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    {f : DyckWordN n → ℝ} (hf : CloneInvariant n f) (j : Fin n)
    (hj : 2 * (j : ℕ) + 2 < 2 * n)
    (h1 : (⟨2 * j + 1, by omega⟩ : Fin (2 * n)) ∉ T) (h2 : (⟨2 * j + 2, hj⟩ : Fin (2 * n)) ∉ T)
    {x y : DyckWordN n} (hx : x ∈ clique n T) (hy : y ∈ clique n T)
    (hkx : addPos n T x = 2 * j + 1) (hky : addPos n T y = 2 * j + 2) : f x = f y := by
  have hfix : T.image (clonePos n j) = T := by
    refine image_clonePos_eq_self j fun i hi => clonePos_of_ne j hj i ?_ ?_
    · intro h
      have he : (⟨2 * j + 1, by omega⟩ : Fin (2 * n)) = i := Fin.ext h.symm
      exact h1 (he ▸ hi)
    · intro h
      have he : (⟨2 * j + 2, hj⟩ : Fin (2 * n)) = i := Fin.ext h.symm
      exact h2 (he ▸ hi)
  obtain ⟨hmem, hkey⟩ := key_cloneMap hT hn j hx
  rw [hfix] at hmem hkey
  have hk : (⟨addPos n T x, addPos_lt hT hn hx⟩ : Fin (2 * n)) = ⟨2 * j + 1, by omega⟩ :=
    Fin.ext hkx
  rw [hk, clonePos_left j hj] at hkey
  have heq : cloneMap n j x = y :=
    addPos_injOn hT hn (mem_coe.mpr hmem) (mem_coe.mpr hy) (by rw [hkey, hky])
  rw [← heq, hf]

/-- **The contrasts at the end of a fibre** (`c ≥ 2`, `f` clone invariant):
the last block `{2c−3, 2c−2}` carries zero contrasts, and the contrasts at
`2c−4`, `2c−5` are explicit in terms of the last value `f x₂`. -/
theorem tail_contrasts {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    (hc : 2 ≤ (clique n T).card) {f : DyckWordN n → ℝ} (hf : CloneInvariant n f) :
    (∀ x ∈ clique n T, (addPos n T x + 2 = 2 * (clique n T).card ∨
        addPos n T x + 3 = 2 * (clique n T).card) →
        contr (clique n T) (addPos n T) f x = 0) ∧
    ∃ x₂ ∈ clique n T, addPos n T x₂ + 2 = 2 * (clique n T).card ∧
      (∀ x ∈ clique n T, addPos n T x + 4 = 2 * (clique n T).card →
        contr (clique n T) (addPos n T) f x = 2 / 3 * (f x - f x₂) ^ 2) ∧
      (∀ x ∈ clique n T, addPos n T x + 5 = 2 * (clique n T).card →
        (∀ y ∈ clique n T, addPos n T y + 4 ≠ 2 * (clique n T).card) →
        contr (clique n T) (addPos n T) f x = 2 / 3 * (f x - f x₂) ^ 2) ∧
      (∀ x ∈ clique n T, addPos n T x + 5 = 2 * (clique n T).card →
        ∀ y ∈ clique n T, addPos n T y + 4 = 2 * (clique n T).card →
        contr (clique n T) (addPos n T) f x
          = 3 / 4 * (f x - (f y + 2 * f x₂) / 3) ^ 2) := by
  obtain ⟨hK1, -, hP, hD, hcn⟩ := tail_facts hT hn hc
  set G := clique n T with hG
  set c := G.card with hcdef
  have eqk : ∀ y ∈ G, ∀ z ∈ G, addPos n T y = addPos n T z → y = z :=
    fun y hy z hz h => addPos_injOn hT hn (mem_coe.mpr hy) (mem_coe.mpr hz) h
  obtain ⟨x₂, hx₂, hk₂⟩ := hP ⟨2 * c - 2, by omega⟩
    (hD _ (Or.inl (by simp only; omega))) (by simp only; omega)
  obtain ⟨x₃, hx₃, hk₃⟩ := hP ⟨2 * c - 3, by omega⟩
    (hD _ (Or.inr (by simp only; omega))) (by simp only; omega)
  simp only at hk₂ hk₃
  have hj : 2 * (c - 2) + 2 < 2 * n := by omega
  have hf32 : f x₃ = f x₂ :=
    swap_in_fibre hT hn hf ⟨c - 2, by omega⟩ hj
      (hD _ (Or.inr (by simp only; omega))) (hD _ (Or.inl (by simp only; omega)))
      hx₃ hx₂ (by simp only; omega) (by simp only; omega)
  have hne32 : x₃ ≠ x₂ := fun h => by rw [h] at hk₃; omega
  -- tail sets
  have tail_eq : ∀ x ∈ G, ∀ (L : Finset (DyckWordN n)),
      (∀ z ∈ L, z ∈ G ∧ addPos n T x < addPos n T z) →
      (∀ z ∈ G, addPos n T x < addPos n T z → z ∈ L) → tailSet G (addPos n T) x = L := by
    intro x _ L h1 h2
    ext z
    simp only [tailSet, mem_filter]
    exact ⟨fun h => h2 z h.1 h.2, fun h => h1 z h⟩
  refine ⟨fun x hx hk => ?_, x₂, hx₂, by omega, fun x hx hk => ?_, fun x hx hk hno => ?_,
    fun x hx hk y hy hky => ?_⟩
  · rcases hk with hk | hk
    · refine contr_of_tail_empty _ _ _ _ (tail_eq x hx ∅ (by simp) fun z hz hz' => ?_)
      have := hK1 z hz; omega
    · rw [contr_of_tail_single _ _ _ x x₂ (tail_eq x hx {x₂}
        (by simp only [mem_singleton, forall_eq]; exact ⟨hx₂, by omega⟩)
        (fun z hz hz' => by
          have := hK1 z hz
          rw [mem_singleton]; exact eqk z hz x₂ hx₂ (by omega))),
        eqk x hx x₃ hx₃ (by omega), hf32]
      ring
  · rw [contr_of_tail_pair _ _ _ x x₃ x₂ hne32 (tail_eq x hx {x₃, x₂}
      (by
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨hx₃, by omega⟩, hx₂, by omega⟩)
      (fun z hz hz' => by
        have := hK1 z hz
        simp only [mem_insert, mem_singleton]
        rcases Nat.lt_or_ge (addPos n T z) (2 * c - 2) with h | h
        · exact Or.inl (eqk z hz x₃ hx₃ (by omega))
        · exact Or.inr (eqk z hz x₂ hx₂ (by omega)))), hf32]
    ring
  · rw [contr_of_tail_pair _ _ _ x x₃ x₂ hne32 (tail_eq x hx {x₃, x₂}
      (by
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨hx₃, by omega⟩, hx₂, by omega⟩)
      (fun z hz hz' => by
        have := hK1 z hz
        have := hno z hz
        simp only [mem_insert, mem_singleton]
        rcases Nat.lt_or_ge (addPos n T z) (2 * c - 2) with h | h
        · exact Or.inl (eqk z hz x₃ hx₃ (by omega))
        · exact Or.inr (eqk z hz x₂ hx₂ (by omega)))), hf32]
    ring
  · have hne43 : y ≠ x₃ := fun h => by rw [h] at hky; omega
    have hne42 : y ≠ x₂ := fun h => by rw [h] at hky; omega
    rw [contr_of_tail_triple _ _ _ x y x₃ x₂ hne43 hne42 hne32 (tail_eq x hx {y, x₃, x₂}
      (by
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨hy, by omega⟩, ⟨hx₃, by omega⟩, hx₂, by omega⟩)
      (fun z hz hz' => by
        have := hK1 z hz
        simp only [mem_insert, mem_singleton]
        rcases Nat.lt_or_ge (addPos n T z) (2 * c - 3) with h | h
        · exact Or.inl (eqk z hz y hy (by omega))
        · rcases Nat.lt_or_ge (addPos n T z) (2 * c - 2) with h' | h'
          · exact Or.inr (Or.inl (eqk z hz x₃ hx₃ (by omega)))
          · exact Or.inr (Or.inr (eqk z hz x₂ hx₂ (by omega))))), hf32]
    ring

/-! ## The per-fibre remainder -/

/-- `Δ_T = E^-_T − (10/3) D_{-,T}` in contrast form. -/
noncomputable def Delta (f : DyckWordN n → ℝ) (T : Finset (Fin (2 * n))) : ℝ :=
  ∑ x ∈ clique n T, (2 * ((clique n T).card : ℝ) - 13 / 3 - (addPos n T x : ℝ)) *
    contr (clique n T) (addPos n T) f x

/-- The contrast at added position `2c − 5` (the credit). -/
noncomputable def good (f : DyckWordN n → ℝ) (T : Finset (Fin (2 * n))) : ℝ :=
  ∑ x ∈ clique n T, if addPos n T x + 5 = 2 * (clique n T).card then
    contr (clique n T) (addPos n T) f x else 0

/-- The contrast at added position `2c − 4` (the deficit). -/
noncomputable def bad (f : DyckWordN n → ℝ) (T : Finset (Fin (2 * n))) : ℝ :=
  ∑ x ∈ clique n T, if addPos n T x + 4 = 2 * (clique n T).card then
    contr (clique n T) (addPos n T) f x else 0

/-- **Per-fibre bound**: `Δ_T ≥ (2/3)·good − (1/3)·bad`. -/
theorem delta_ge {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    {f : DyckWordN n → ℝ} (hf : CloneInvariant n f) :
    2 / 3 * good f T - 1 / 3 * bad f T ≤ Delta f T := by
  unfold Delta good bad
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have h0 := contr_nonneg (clique n T) (addPos n T) f x
  rcases le_or_gt 2 (clique n T).card with hc | hc
  · obtain ⟨hZ, -⟩ := tail_contrasts hT hn hc hf
    obtain ⟨hK1, -⟩ := tail_facts hT hn hc
    have hk := hK1 x hx
    set c := (clique n T).card
    set a := addPos n T x
    set C := contr (clique n T) (addPos n T) f x
    rcases (show a + 5 < 2 * c ∨ a + 5 = 2 * c ∨ a + 4 = 2 * c ∨ a + 3 = 2 * c ∨
        a + 2 = 2 * c by omega) with h | h | h | h | h
    · rw [if_neg (by omega), if_neg (by omega)]
      have hr : (a : ℝ) + 6 ≤ 2 * (c : ℝ) := by exact_mod_cast (by omega : a + 6 ≤ 2 * c)
      nlinarith
    · rw [if_pos h, if_neg (by omega)]
      have hr : (a : ℝ) + 5 = 2 * (c : ℝ) := by exact_mod_cast h
      have hcoef : 2 * (c : ℝ) - 13 / 3 - a = 2 / 3 := by linarith
      rw [hcoef]; linarith
    · rw [if_neg (by omega), if_pos h]
      have hr : (a : ℝ) + 4 = 2 * (c : ℝ) := by exact_mod_cast h
      have hcoef : 2 * (c : ℝ) - 13 / 3 - a = -1 / 3 := by linarith
      rw [hcoef]; linarith
    · have hC : C = 0 := hZ x hx (Or.inr h)
      rw [if_neg (by omega), if_neg (by omega), hC]; simp
    · have hC : C = 0 := hZ x hx (Or.inl h)
      rw [if_neg (by omega), if_neg (by omega), hC]; simp
  · have htail : tailSet (clique n T) (addPos n T) x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      simp only [tailSet, mem_filter] at hy
      have hxy : x = y := Finset.card_le_one.mp (by omega) x hx y hy.1
      rw [hxy] at hy
      exact lt_irrefl _ hy.2
    rw [contr_of_tail_empty _ _ _ _ htail]
    split_ifs <;> simp

/-! ## Paying the deficit -/

/-- `2c − 4 ∈ T` (for `c ≥ 3`): the block before the last one has its second
position occupied. -/
def Apred (T : Finset (Fin (2 * n))) : Prop :=
  3 ≤ (clique n T).card ∧ ∃ i ∈ T, (i : ℕ) + 4 = 2 * (clique n T).card

/-- `2c − 5 ∈ T` (for `c ≥ 3`). -/
def Bpred (T : Finset (Fin (2 * n))) : Prop :=
  3 ≤ (clique n T).card ∧ ∃ i ∈ T, (i : ℕ) + 5 = 2 * (clique n T).card

instance (T : Finset (Fin (2 * n))) : Decidable (Apred T) := by unfold Apred; infer_instance
instance (T : Finset (Fin (2 * n))) : Decidable (Bpred T) := by unfold Bpred; infer_instance

/-- A filtered sum over a fibre picks out the unique completion with a given
added position. -/
lemma sum_ite_key {T : Finset (Fin (2 * n))} (P : ℕ → Prop) [DecidablePred P]
    (F : DyckWordN n → ℝ) {x₀ : DyckWordN n}
    (hx₀ : x₀ ∈ clique n T) (hP : ∀ x ∈ clique n T, P (addPos n T x) → x = x₀)
    (hP₀ : P (addPos n T x₀)) :
    (∑ x ∈ clique n T, if P (addPos n T x) then F x else 0) = F x₀ := by
  rw [Finset.sum_eq_single_of_mem x₀ hx₀ fun b hb hne => if_neg fun h => hne (hP b hb h),
    if_pos hP₀]

lemma sum_ite_key_zero {T : Finset (Fin (2 * n))} (P : ℕ → Prop) [DecidablePred P]
    (F : DyckWordN n → ℝ) (hP : ∀ x ∈ clique n T, ¬ P (addPos n T x)) :
    (∑ x ∈ clique n T, if P (addPos n T x) then F x else 0) = 0 :=
  Finset.sum_eq_zero fun x hx => if_neg (hP x hx)

/-- The added position of a completion is not in the core. -/
lemma addPos_notMem {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    {x : DyckWordN n} (hx : x ∈ clique n T) {i : Fin (2 * n)} (hi : i ∈ T) :
    addPos n T x ≠ i := by
  obtain ⟨a, haT, -, hpa⟩ := mem_clique_decomp hT hn hx
  rw [hpa]
  intro h
  exact haT (by rw [Fin.ext h]; exact hi)

lemma good_nonneg (f : DyckWordN n → ℝ) (T : Finset (Fin (2 * n))) : 0 ≤ good f T :=
  Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact contr_nonneg _ _ _ _
    · exact le_rfl

/-- **The deficit is either absent, paid inside the fibre, or to be paid by the
partner**: `(2/3) good − (1/3) bad ≥ (2/3)[A] good − (1/3)[B] bad`. -/
theorem phi_ge_psi {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    {f : DyckWordN n → ℝ} (hf : CloneInvariant n f) :
    2 / 3 * (if Apred T then good f T else 0) - 1 / 3 * (if Bpred T then bad f T else 0)
      ≤ 2 / 3 * good f T - 1 / 3 * bad f T := by
  rcases lt_or_ge (clique n T).card 3 with hc | hc
  · -- `c ≤ 2`: nothing at positions `2c − 4`, `2c − 5`
    have hA : ¬ Apred T := fun h => by have := h.1; omega
    have hB : ¬ Bpred T := fun h => by have := h.1; omega
    rw [if_neg hA, if_neg hB]
    have hgood : good f T = 0 :=
      sum_ite_key_zero (fun a => a + 5 = 2 * (clique n T).card) _ fun x _ => by omega
    have hbad : bad f T = 0 := by
      refine sum_ite_key_zero (fun a => a + 4 = 2 * (clique n T).card) _ fun x hx h => ?_
      rcases lt_or_ge (clique n T).card 2 with hc1 | hc2
      · omega
      · have := (tail_facts hT hn hc2).2.1 x hx
        omega
    rw [hgood, hbad]
  have hc2 : 2 ≤ (clique n T).card := by omega
  obtain ⟨hK1, hK0, hP, hD, hcn⟩ := tail_facts hT hn hc2
  set c := (clique n T).card with hcdef
  by_cases hA : Apred T
  · obtain ⟨i, hiT, hi⟩ := hA.2
    have hbad : bad f T = 0 :=
      sum_ite_key_zero (fun a => a + 4 = 2 * c) _ fun x hx h =>
        addPos_notMem hT hn hx hiT (by omega)
    rw [if_pos hA, hbad]
    split_ifs <;> norm_num
  by_cases hB : Bpred T
  · obtain ⟨i, hiT, hi⟩ := hB.2
    have hgood : good f T = 0 :=
      sum_ite_key_zero (fun a => a + 5 = 2 * c) _ fun x hx h =>
        addPos_notMem hT hn hx hiT (by omega)
    rw [if_neg hA, if_pos hB, hgood]
  -- both positions `2c − 5`, `2c − 4` vacant: two completions in that block
  rw [if_neg hA, if_neg hB]
  have h4 : (⟨2 * c - 4, by omega⟩ : Fin (2 * n)) ∉ T :=
    fun h => hA ⟨hc, _, h, by simp only; omega⟩
  have h5 : (⟨2 * c - 5, by omega⟩ : Fin (2 * n)) ∉ T :=
    fun h => hB ⟨hc, _, h, by simp only; omega⟩
  obtain ⟨x₄, hx₄, hk₄⟩ := hP _ h4 (by simp only; omega)
  obtain ⟨x₅, hx₅, hk₅⟩ := hP _ h5 (by simp only; omega)
  simp only at hk₄ hk₅
  have hj : 2 * (c - 3) + 2 < 2 * n := by omega
  have hf54 : f x₅ = f x₄ :=
    swap_in_fibre hT hn hf ⟨c - 3, by omega⟩ hj
      (by rw [show (⟨2 * (c - 3) + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * c - 5, by omega⟩ from
          Fin.ext (show 2 * (c - 3) + 1 = 2 * c - 5 by omega)]; exact h5)
      (by rw [show (⟨2 * (c - 3) + 2, hj⟩ : Fin (2 * n)) = ⟨2 * c - 4, by omega⟩ from
          Fin.ext (show 2 * (c - 3) + 2 = 2 * c - 4 by omega)]; exact h4)
      hx₅ hx₄ (by simp only; omega) (by simp only; omega)
  obtain ⟨-, x₂, hx₂, -, hC4, -, hC5⟩ := tail_contrasts hT hn hc2 hf
  have eqk : ∀ y ∈ clique n T, ∀ z ∈ clique n T, addPos n T y = addPos n T z → y = z :=
    fun y hy z hz h => addPos_injOn hT hn (mem_coe.mpr hy) (mem_coe.mpr hz) h
  have hgood : good f T = contr (clique n T) (addPos n T) f x₅ :=
    sum_ite_key (fun a => a + 5 = 2 * c) _ hx₅
      (fun x hx h => eqk x hx x₅ hx₅ (by omega)) (show addPos n T x₅ + 5 = 2 * c by omega)
  have hbad : bad f T = contr (clique n T) (addPos n T) f x₄ :=
    sum_ite_key (fun a => a + 4 = 2 * c) _ hx₄
      (fun x hx h => eqk x hx x₄ hx₄ (by omega)) (show addPos n T x₄ + 4 = 2 * c by omega)
  rw [hgood, hbad, hC5 x₅ hx₅ (by omega) x₄ hx₄ (by omega), hC4 x₄ hx₄ (by omega), hf54]
  nlinarith [sq_nonneg (f x₄ - f x₂)]

end AllCut
end DyckCert
