/-
The variance toolkit.

* conditional averages `condAvg` are self-adjoint and idempotent, so
  `∑ (f - E[f|key])² = ∑ f² - ∑ E[f|key]²` (law of total variance, unnormalised);
* the conditional variance is the sum of the class spreads `varSum`;
* the clique energy formula `dirich n f = ∑_T |C_T| · V(C_T)` (paper eq. (cliques)).
-/
import Dyckcert.SpectralGap.Statements
namespace DyckCert
namespace GapTwelve

open Finset MatroidPoincare

variable {n : ℕ}

section CondAvg

variable {κ : Type*} [DecidableEq κ]

/-- The size of the class of `x`, as a real number. -/
noncomputable def ccard (key : DyckWordN n → κ) (x : DyckWordN n) : ℝ :=
  ((univ.filter fun y => key y = key x).card : ℝ)

lemma ccard_pos (key : DyckWordN n → κ) (x : DyckWordN n) : 0 < ccard key x := by
  unfold ccard
  exact_mod_cast Finset.card_pos.mpr ⟨x, by simp⟩

lemma ccard_congr (key : DyckWordN n → κ) {x y : DyckWordN n} (h : key x = key y) :
    ccard key x = ccard key y := by
  unfold ccard; rw [h]

lemma condAvg_eq_sum (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    condAvg n key f x = (∑ y, if key y = key x then f y else 0) / ccard key x := by
  simp only [condAvg, avgOn, Finset.sum_filter, ccard]

lemma condAvg_congr (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) {x y : DyckWordN n}
    (h : key x = key y) : condAvg n key f x = condAvg n key f y := by
  simp only [condAvg, h]

/-- **Self-adjointness** of the conditional average. -/
theorem sum_mul_condAvg_comm (key : DyckWordN n → κ) (f g : DyckWordN n → ℝ) :
    ∑ x, f x * condAvg n key g x = ∑ x, condAvg n key f x * g x := by
  have h1 : ∀ x, f x * condAvg n key g x
      = ∑ y, if key y = key x then f x * g y / ccard key x else 0 := by
    intro x
    rw [condAvg_eq_sum, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have h2 : ∀ x, condAvg n key f x * g x
      = ∑ y, if key y = key x then f y * g x / ccard key x else 0 := by
    intro x
    rw [condAvg_eq_sum, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : key x = key y
  · rw [if_pos hxy, if_pos hxy.symm, ccard_congr key hxy]
  · rw [if_neg hxy, if_neg (Ne.symm hxy)]

/-- The conditional average of a key-measurable function is itself. -/
lemma condAvg_of_measurable (key : DyckWordN n → κ) (g : DyckWordN n → ℝ)
    (hg : ∀ x y, key x = key y → g x = g y) (x : DyckWordN n) :
    condAvg n key g x = g x := by
  rw [condAvg, avgOn]
  have hc : ∀ y ∈ univ.filter (fun y => key y = key x), g y = g x := by
    intro y hy
    rw [Finset.mem_filter] at hy
    exact hg y x hy.2
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  have := ccard_pos key x
  unfold ccard at this
  field_simp

/-- **Idempotence**. -/
lemma condAvg_idem (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    condAvg n key (condAvg n key f) x = condAvg n key f x :=
  condAvg_of_measurable key _ (fun _ _ h => condAvg_congr key f h) x

/-- A key-measurable factor can be pulled through the conditional average. -/
theorem sum_measurable_mul (key : DyckWordN n → κ) (f g : DyckWordN n → ℝ)
    (hg : ∀ x y, key x = key y → g x = g y) :
    ∑ x, g x * f x = ∑ x, g x * condAvg n key f x := by
  rw [sum_mul_condAvg_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [condAvg_of_measurable key g hg x]

/-- `∑ E[f|key] · E[g|key] = ∑ f · E[g|key]`. -/
lemma sum_condAvg_mul_condAvg (key : DyckWordN n → κ) (f g : DyckWordN n → ℝ) :
    ∑ x, condAvg n key f x * condAvg n key g x = ∑ x, f x * condAvg n key g x := by
  rw [sum_mul_condAvg_comm key f g, sum_mul_condAvg_comm key (condAvg n key f) g]
  exact Finset.sum_congr rfl fun x _ => by rw [condAvg_idem]

/-- **Law of total variance** (unnormalised). -/
theorem sum_sq_sub_condAvg (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) :
    ∑ x, (f x - condAvg n key f x) ^ 2
      = ∑ x, f x ^ 2 - ∑ x, condAvg n key f x ^ 2 := by
  have h := sum_condAvg_mul_condAvg key f f
  have e : ∀ x, (f x - condAvg n key f x) ^ 2
      = f x ^ 2 - 2 * (f x * condAvg n key f x) + condAvg n key f x ^ 2 := fun x => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [sq] at h ⊢
  rw [← h]
  ring

end CondAvg

section VarSum

variable {β : Type*}

lemma varSum_nonneg (C : Finset β) (g : β → ℝ) : 0 ≤ varSum C g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The mean minimises the spread: testing with any other centre only increases it. -/
lemma varSum_le_sum_sq (C : Finset β) (g : β → ℝ) (c : ℝ) :
    varSum C g ≤ ∑ z ∈ C, (g z - c) ^ 2 := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [varSum]
  · have hc : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
    set μ := (∑ w ∈ C, g w) / C.card with hμ
    have hsum : ∑ w ∈ C, g w = C.card * μ := by rw [hμ]; field_simp
    have hid : ∑ z ∈ C, (g z - c) ^ 2 = varSum C g + C.card * (μ - c) ^ 2 := by
      unfold varSum
      rw [← hμ]
      have e : ∀ z, (g z - c) ^ 2 = (g z - μ) ^ 2 + 2 * (μ - c) * g z - (μ ^ 2 - c ^ 2) :=
        fun z => by ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hsum]
      ring
    rw [hid]
    nlinarith [sq_nonneg (μ - c)]

/-- A family with at most one member has no spread. -/
lemma varSum_eq_zero_of_card_le_one (C : Finset β) (g : β → ℝ) (h : C.card ≤ 1) :
    varSum C g = 0 := by
  rcases Nat.lt_or_ge C.card 1 with h0 | h1
  · have : C = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; simp [varSum]
  · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (le_antisymm h h1)
    simp [varSum]

/-- **Pair expansion**: `∑_{x,y ∈ C} (g x − g y)² = 2 |C| V(C)`. -/
lemma sum_pairs_sq (C : Finset β) (g : β → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, (g x - g y) ^ 2 = 2 * C.card * varSum C g := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [varSum]
  · have hc : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
    set μ := (∑ w ∈ C, g w) / C.card with hμ
    have hdev : ∑ w ∈ C, (g w - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hμ]
      field_simp
      ring
    have e : ∀ x y, (g x - g y) ^ 2
        = (g x - μ) ^ 2 + (g y - μ) ^ 2 - 2 * (g x - μ) * (g y - μ) := fun x y => by ring
    have hin : ∀ x ∈ C, ∑ y ∈ C, (g x - g y) ^ 2
        = C.card * (g x - μ) ^ 2 + ∑ y ∈ C, (g y - μ) ^ 2 := by
      intro x _
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hdev,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    unfold varSum
    rw [← hμ]
    ring

/-- **Disjoint subfamilies** (paper: "testing each spread with the full group's mean can
only increase it"): the spreads of the classes of a partition of `C` add up to at most the
spread of `C`. -/
lemma sum_varSum_filter_le {κ : Type*} [DecidableEq κ] (C : Finset β) (key : β → κ)
    (K : Finset κ) (g : β → ℝ) :
    ∑ k ∈ K, varSum (C.filter fun z => key z = k) g ≤ varSum C g := by
  set μ := (∑ w ∈ C, g w) / C.card with hμ
  have h1 : ∀ k ∈ K, varSum (C.filter fun z => key z = k) g
      ≤ ∑ z ∈ C.filter (fun z => key z = k), (g z - μ) ^ 2 :=
    fun k _ => varSum_le_sum_sq _ g μ
  refine le_trans (Finset.sum_le_sum h1) ?_
  have h2 : ∑ k ∈ K, ∑ z ∈ C.filter (fun z => key z = k), (g z - μ) ^ 2
      = ∑ z ∈ C.filter (fun z => key z ∈ K), (g z - μ) ^ 2 := by
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_ite_eq]
  rw [h2]
  unfold varSum
  rw [← hμ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => sq_nonneg _

end VarSum

section Energy

open Cliques

/-- Every legal edge lies in exactly one completion clique (generic form of
`OrderedDegree.sum_facet_psi`). -/
lemma sum_facet_pairs (hn : 1 ≤ n) (F : DyckWordN n → DyckWordN n → ℝ)
    (hF : ∀ x, F x x = 0) :
    ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
        ∑ x ∈ clique n I, ∑ y ∈ clique n I, F x y
      = ∑ x, ∑ y, if Adj n x y then F x y else 0 := by
  classical
  have hstep1 : ∀ I : Finset (Fin (2 * n)),
      ∑ x ∈ clique n I, ∑ y ∈ clique n I, F x y
        = ∑ x : DyckWordN n, ∑ y : DyckWordN n,
            if x ∈ clique n I ∧ y ∈ clique n I then F x y else 0 := by
    intro I
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ clique n I)]
    have hz : ∑ x ∈ univ.filter (fun x => x ∉ clique n I), ∑ y : DyckWordN n,
        (if x ∈ clique n I ∧ y ∈ clique n I then F x y else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_
      rw [mem_filter] at hx
      rw [if_neg (fun h => hx.2 h.1)]
    rw [hz, add_zero, Finset.filter_mem_eq_inter, univ_inter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun y => y ∈ clique n I)]
    have hz2 : ∑ y ∈ univ.filter (fun y => y ∉ clique n I),
        (if x ∈ clique n I ∧ y ∈ clique n I then F x y else 0) = 0 := by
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
  · rw [hF, smul_zero, if_neg (fun h => h.1 rfl)]
  · by_cases hAdj : Adj n x y
    · rw [clique_filter_of_adj n hAdj, if_pos hAdj, Finset.card_singleton, one_smul]
    · rw [clique_filter_of_not_adj n hn hne hAdj, if_neg hAdj, Finset.card_empty,
        zero_smul]

/-- **The clique energy formula** (paper eq. (cliques)), unnormalised:
`𝓔(f) = ∑_T |C_T| · V(C_T)`. -/
theorem dirich_eq_cliques (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    dirich n f = ∑ I ∈ (univ : Finset (Fin (2 * n))).powersetCard (n - 1),
      (cdeg n I : ℝ) * varSum (clique n I) f := by
  have h := sum_facet_pairs hn (fun x y => (f x - f y) ^ 2) (fun x => by simp)
  have hd : dirich n f = (∑ x, ∑ y, if Adj n x y then (f x - f y) ^ 2 else 0) / 2 := by
    unfold dirich
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [hd, ← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [sum_pairs_sq, cdeg]
  ring

end Energy

end GapTwelve
end DyckCert
