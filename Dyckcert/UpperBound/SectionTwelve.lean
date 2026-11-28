/-
Paper §`sec:mixing`: entropy decay, warm start, and mixing.

The state space is finite and the chain is an explicit symmetric stochastic
matrix, so the continuous-time semigroup `S_t = e^{t(P−I)}` is the exponential
of a continuous linear endomorphism of the finite-dimensional space
`DyckWordN n → ℝ`; no measure theory or semigroup theory is needed.
-/
import Dyckcert.UpperBound.UpperAssembly
namespace DyckCert
namespace SectionTwelve

open Finset
open NormedSpace
open scoped Nat

/-! ## §1  The transition operator as a continuous linear map -/

/-- Row-vector action `v ↦ vP` of the transition matrix, as a linear map. -/
noncomputable def PopLin (n : ℕ) : (DyckWordN n → ℝ) →ₗ[ℝ] (DyckWordN n → ℝ) where
  toFun v := fun y => ∑ x, v x * (P n x y : ℝ)
  map_add' u v := by
    funext y
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  map_smul' c v := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- Row-vector action `v ↦ vP`, as a continuous linear map. -/
noncomputable def Pop (n : ℕ) : (DyckWordN n → ℝ) →L[ℝ] (DyckWordN n → ℝ) :=
  LinearMap.toContinuousLinearMap (PopLin n)

@[simp] lemma Pop_apply (n : ℕ) (v : DyckWordN n → ℝ) (y : DyckWordN n) :
    Pop n v y = ∑ x, v x * (P n x y : ℝ) := rfl

/-- The generator of the continuous-time chain, `P − I`. -/
noncomputable def Gen (n : ℕ) : (DyckWordN n → ℝ) →L[ℝ] (DyckWordN n → ℝ) :=
  Pop n - 1

@[simp] lemma Gen_apply (n : ℕ) (v : DyckWordN n → ℝ) (y : DyckWordN n) :
    Gen n v y = (∑ x, v x * (P n x y : ℝ)) - v y := rfl

/-- **The continuous-time semigroup** `S_t = e^{t(P−I)}` acting on row vectors:
`contDist n μ t` is the law at time `t` of the continuous-time chain started
from `μ`. -/
noncomputable def contDist (n : ℕ) (μ : DyckWordN n → ℝ) (t : ℝ) : DyckWordN n → ℝ :=
  exp (t • Gen n) μ

/-! ## §2  Termwise evaluation of the exponential -/

section ExpApply

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The Taylor series of `exp A` may be applied to a vector termwise. -/
lemma exp_apply_eq_tsum (A : E →L[ℝ] E) (v : E) :
    exp A v = ∑' k : ℕ, ((k ! : ℝ)⁻¹) • ((A ^ k) v) := by
  have hsum : Summable fun k : ℕ => ((k ! : ℝ)⁻¹) • A ^ k := expSeries_summable' A
  have h := (ContinuousLinearMap.apply ℝ E v).map_tsum hsum
  rw [exp_eq_tsum ℝ]
  simpa using h

/-- More generally, a continuous linear functional passes through the series. -/
lemma exp_apply_map_eq_tsum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] E) (v : E) (Lm : E →L[ℝ] F) :
    Lm (exp A v) = ∑' k : ℕ, ((k ! : ℝ)⁻¹) • Lm ((A ^ k) v) := by
  have hsum : Summable fun k : ℕ => ((k ! : ℝ)⁻¹) • A ^ k := expSeries_summable' A
  have h := (Lm.comp (ContinuousLinearMap.apply ℝ E v)).map_tsum hsum
  rw [exp_eq_tsum ℝ]
  simpa using h

/-- If `A` kills `v`, then `exp A` fixes `v`. -/
lemma exp_apply_of_apply_eq_zero {A : E →L[ℝ] E} {v : E} (h : A v = 0) :
    exp A v = v := by
  rw [exp_apply_eq_tsum]
  have hz : ∀ k : ℕ, k ≠ 0 → ((k ! : ℝ)⁻¹) • ((A ^ k) v) = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    simp [h]
  rw [tsum_eq_single 0 hz]
  simp

/-- If a continuous linear map `Lm` annihilates the range of `A`, it does not
see `exp A`. -/
lemma exp_apply_map_eq_of_comp_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : E →L[ℝ] E} (Lm : E →L[ℝ] F)
    (h : ∀ w, Lm (A w) = 0) (v : E) : Lm (exp A v) = Lm v := by
  rw [exp_apply_map_eq_tsum]
  have hz : ∀ k : ℕ, k ≠ 0 → ((k ! : ℝ)⁻¹) • Lm ((A ^ k) v) = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ']
    simp [h]
  rw [tsum_eq_single 0 hz]
  simp

end ExpApply

section ExpScalar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- `exp (r · 1) = e^r · 1` in any real Banach algebra. -/
lemma exp_real_smul_one (r : ℝ) : exp (r • (1 : A)) = Real.exp r • (1 : A) := by
  have h1 : (r • (1 : A)) = algebraMap ℝ A r := (Algebra.algebraMap_eq_smul_one r).symm
  have h2 : (Real.exp r • (1 : A)) = algebraMap ℝ A (Real.exp r) :=
    (Algebra.algebraMap_eq_smul_one _).symm
  rw [h1, h2, ← algebraMap_exp_comm]
  congr 1
  rw [Real.exp_eq_exp_ℝ]

lemma mem_expSeries_eball (x : A) :
    x ∈ Metric.eball (0 : A) (expSeries ℝ A).radius := by
  rw [expSeries_radius_eq_top, Metric.eball_top_eq_univ]
  exact Set.mem_univ x

/-- Splitting off a scalar summand from the exponential. -/
lemma exp_add_smul_one (x : A) (r : ℝ) :
    exp (x + r • (1 : A)) = Real.exp r • exp x := by
  have hcomm : Commute x (r • (1 : A)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commutes r x).symm
  rw [exp_add_of_commute_of_mem_ball hcomm (mem_expSeries_eball x)
      (mem_expSeries_eball (r • (1 : A))), exp_real_smul_one, mul_smul_comm, mul_one]

end ExpScalar

/-! ## §3  The semigroup is a semigroup of probability kernels -/

/-- The uniform law as a real vector. -/
noncomputable def piR (n : ℕ) : DyckWordN n → ℝ := fun x => ((pi' n x : ℚ) : ℝ)

lemma piR_apply (n : ℕ) (x : DyckWordN n) :
    piR n x = ((Fintype.card (DyckWordN n) : ℝ))⁻¹ := by
  simp [piR, pi']

/-- Total mass, as a continuous linear functional. -/
noncomputable def massLin (n : ℕ) : (DyckWordN n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ y, v y
  map_add' u v := by simp only [Pi.add_apply]; rw [Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- Total mass, as a continuous linear functional. -/
noncomputable def massL (n : ℕ) : (DyckWordN n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (massLin n)

@[simp] lemma massL_apply (n : ℕ) (v : DyckWordN n → ℝ) : massL n v = ∑ y, v y := rfl

lemma sum_P_row_real (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    ∑ y, (P n x y : ℝ) = 1 := by
  have h := sum_P_eq_one_rat n hn x
  exact_mod_cast h

lemma sum_P_col_real (n : ℕ) (hn : 1 ≤ n) (y : DyckWordN n) :
    ∑ x, (P n x y : ℝ) = 1 := by
  have h := sum_P_col_eq_one n hn y
  exact_mod_cast h

/-- The generator annihilates the uniform law. -/
lemma Gen_piR (n : ℕ) (hn : 1 ≤ n) : Gen n (piR n) = 0 := by
  funext y
  rw [Gen_apply, Pi.zero_apply]
  have h : ∑ x, piR n x * (P n x y : ℝ)
      = ((Fintype.card (DyckWordN n) : ℝ))⁻¹ * ∑ x, (P n x y : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [piR_apply]
  rw [h, sum_P_col_real n hn y, mul_one, piR_apply, sub_self]

/-- The generator preserves total mass. -/
lemma massL_Gen (n : ℕ) (hn : 1 ≤ n) (v : DyckWordN n → ℝ) : massL n (Gen n v) = 0 := by
  have h1 : ∑ y, ((∑ x, v x * (P n x y : ℝ)) - v y)
      = (∑ y, ∑ x, v x * (P n x y : ℝ)) - ∑ y, v y := by
    rw [Finset.sum_sub_distrib]
  have h2 : ∑ y, ∑ x, v x * (P n x y : ℝ) = ∑ x, v x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, sum_P_row_real n hn x, mul_one]
  simp only [massL_apply, Gen_apply]
  rw [h1, h2, sub_self]

@[simp] lemma contDist_zero (n : ℕ) (μ : DyckWordN n → ℝ) : contDist n μ 0 = μ := by
  simp [contDist]

/-- **The uniform law is fixed by the continuous-time semigroup.** -/
theorem contDist_piR (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : contDist n (piR n) t = piR n := by
  refine exp_apply_of_apply_eq_zero ?_
  rw [ContinuousLinearMap.smul_apply, Gen_piR n hn, smul_zero]

/-- **The semigroup preserves total mass.** -/
theorem contDist_mass (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ) (t : ℝ) :
    ∑ y, contDist n μ t y = ∑ y, μ y := by
  have h : ∀ w : DyckWordN n → ℝ, massL n ((t • Gen n) w) = 0 := by
    intro w
    rw [ContinuousLinearMap.smul_apply, map_smul, massL_Gen n hn, smul_zero]
  exact exp_apply_map_eq_of_comp_eq_zero (massL n) h μ

/-! ## §4  The Poisson (uniformization) representation and positivity -/

lemma P_nonneg_real (n : ℕ) (x y : DyckWordN n) : (0 : ℝ) ≤ (P n x y : ℝ) := by
  exact_mod_cast P_nonneg n x y

lemma Pop_pow_nonneg (n : ℕ) (k : ℕ) : ∀ v : DyckWordN n → ℝ, (∀ x, 0 ≤ v x) →
    ∀ y, 0 ≤ ((Pop n ^ k) v) y := by
  induction k with
  | zero => intro v hv y; simpa using hv y
  | succ k ih =>
      intro v hv y
      have h : ((Pop n ^ (k + 1)) v) y = ((Pop n ^ k) (Pop n v)) y := by
        rw [pow_succ]; rfl
      rw [h]
      exact ih (Pop n v)
        (fun x => Finset.sum_nonneg fun z _ => mul_nonneg (hv z) (P_nonneg_real n z x)) y

/-- `e^{t(P−I)} = e^{−t} e^{tP}`. -/
lemma exp_smul_Gen (n : ℕ) (t : ℝ) :
    exp (t • Gen n) = Real.exp (-t) • exp (t • Pop n) := by
  have hdec : t • Gen n
      = t • Pop n + (-t) • (1 : (DyckWordN n → ℝ) →L[ℝ] DyckWordN n → ℝ) := by
    rw [Gen, smul_sub, neg_smul]
    abel
  rw [hdec, exp_add_smul_one]

/-- **The Poisson representation of the semigroup** (paper §`sec:mixing`): the law at
time `t` is the `Poisson(t)`-mixture of the discrete-time laws. -/
theorem contDist_poisson (n : ℕ) (μ : DyckWordN n → ℝ) (t : ℝ) (y : DyckWordN n) :
    contDist n μ t y
      = Real.exp (-t) * ∑' k : ℕ, ((k ! : ℝ)⁻¹ * t ^ k) * (((Pop n) ^ k) μ y) := by
  have h1 : contDist n μ t y = Real.exp (-t) * (exp (t • Pop n) μ y) := by
    unfold contDist
    rw [exp_smul_Gen]
    simp
  have h2 : exp (t • Pop n) μ y
      = ∑' k : ℕ, ((k ! : ℝ)⁻¹ * t ^ k) * (((Pop n) ^ k) μ y) := by
    have h := exp_apply_map_eq_tsum (t • Pop n) μ
      (ContinuousLinearMap.proj y : (DyckWordN n → ℝ) →L[ℝ] ℝ)
    simp only [ContinuousLinearMap.proj_apply] at h
    rw [h]
    refine tsum_congr fun k => ?_
    rw [smul_pow]
    simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2]

/-- **The semigroup preserves nonnegativity.** -/
theorem contDist_nonneg (n : ℕ) (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 ≤ μ x) {t : ℝ}
    (ht : 0 ≤ t) (y : DyckWordN n) : 0 ≤ contDist n μ t y := by
  rw [contDist_poisson]
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k => ?_)
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht k)) (Pop_pow_nonneg n k μ hμ y)

/-- **`contDist` is a probability vector.** -/
theorem contDist_isProb (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∀ y, 0 ≤ contDist n μ t y) ∧ ∑ y, contDist n μ t y = 1 :=
  ⟨fun y => contDist_nonneg n μ hμ ht y, by rw [contDist_mass n hn μ t, hsum]⟩

/-! ## §5  Each edge of the legal-transposition graph carries exactly one proposal

Two distinct Dyck words differ in exactly two coordinates, so the proposal pair
realizing a nonloop move is determined by its endpoints.  Consequently
`P n x y = 1/N_n` on edges, which is what turns the `P`-weighted Dirichlet form
into the paper's edge-counted dissipation `D_n`. -/

/-- For distinct `x ≠ y`, at most one proposal pair sends `x` to `y`. -/
lemma step_pair_unique (n : ℕ) {x y : DyckWordN n} (hxy : x ≠ y)
    {i j k l : Fin (2 * n)} (hij : i < j) (hkl : k < l)
    (h1 : step n x i j = y) (h2 : step n x k l = y) : i = k ∧ j = l := by
  have hy1 : y.1 = swapWord n x.1 i j := by
    by_cases hd : IsDyck n (swapWord n x.1 i j)
    · rw [step_eq_of_legal x i j hd] at h1; rw [← h1]
    · exact absurd ((step_eq_of_illegal x i j hd).symm.trans h1) hxy
  have hy2 : y.1 = swapWord n x.1 k l := by
    by_cases hd : IsDyck n (swapWord n x.1 k l)
    · rw [step_eq_of_legal x k l hd] at h2; rw [← h2]
    · exact absurd ((step_eq_of_illegal x k l hd).symm.trans h2) hxy
  have hne2 : x.1 k ≠ x.1 l := fun hc =>
    hxy ((step_eq_self_of_eq x k l hc).symm.trans h2)
  have hyk : y.1 k = x.1 l := by rw [hy2]; simp [swapWord, Equiv.swap_apply_left]
  have hyl : y.1 l = x.1 k := by rw [hy2]; simp [swapWord, Equiv.swap_apply_right]
  have hk : k = i ∨ k = j := by
    by_contra hc
    push_neg at hc
    have e1 : y.1 k = x.1 k := by
      rw [hy1]; exact swapWord_apply_of_ne n x.1 i j k hc.1 hc.2
    exact hne2 (e1.symm.trans hyk)
  have hl : l = i ∨ l = j := by
    by_contra hc
    push_neg at hc
    have e1 : y.1 l = x.1 l := by
      rw [hy1]; exact swapWord_apply_of_ne n x.1 i j l hc.1 hc.2
    exact hne2 (e1.symm.trans hyl).symm
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · rw [hk, hl] at hkl; exact absurd hkl (lt_irrefl i)
  · exact ⟨hk.symm, hl.symm⟩
  · rw [hk, hl] at hkl; exact absurd hkl (not_lt.mpr hij.le)
  · rw [hk, hl] at hkl; exact absurd hkl (lt_irrefl j)

/-- The number of proposals realizing a given nonloop move is `1` on edges and
`0` off edges. -/
lemma card_step_pairs_of_ne (n : ℕ) {x y : DyckWordN n} (hxy : x ≠ y) :
    (univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1 < p.2 ∧ step n x p.1 p.2 = y).card = if Adj n x y then 1 else 0 := by
  classical
  set S := (univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
      p.1 < p.2 ∧ step n x p.1 p.2 = y) with hS
  have hmemS : ∀ p : Fin (2 * n) × Fin (2 * n),
      p ∈ S ↔ (p.1 < p.2 ∧ step n x p.1 p.2 = y) := by
    intro p
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hadj : Adj n x y
  · rw [if_pos hadj]
    obtain ⟨-, i, j, hij, hstep⟩ := hadj
    have hle : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [hmemS] at ha hb
      obtain ⟨e1, e2⟩ := step_pair_unique n hxy ha.1 hb.1 ha.2 hb.2
      exact Prod.ext e1 e2
    have hpos : 0 < S.card :=
      Finset.card_pos.mpr ⟨(i, j), (hmemS (i, j)).mpr ⟨hij, hstep⟩⟩
    omega
  · rw [if_neg hadj, Finset.card_eq_zero, hS, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ - ⟨hab, hstep⟩
    exact hadj ⟨hxy, a, b, hab, hstep⟩

/-- **Off the diagonal the transition matrix is `1/N_n` on edges and `0`
elsewhere.** -/
lemma P_eq_of_ne (n : ℕ) {x y : DyckWordN n} (hxy : x ≠ y) :
    (P n x y : ℝ) = (if Adj n x y then (1 : ℝ) else 0) / (numPairs n : ℝ) := by
  have h := card_step_pairs_of_ne n hxy
  simp only [P]
  push_cast
  rw [h]
  by_cases hadj : Adj n x y <;> simp [hadj]

/-! ## §6  The algebraic dissipation identity -/

lemma card_pos_real (n : ℕ) : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
  have h : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  exact_mod_cast h

lemma P_symm_real (n : ℕ) (x y : DyckWordN n) : (P n x y : ℝ) = (P n y x : ℝ) := by
  have h := P_symm n x y
  exact_mod_cast h

/-- The `P`-weighted Dirichlet form is the edge-counted dissipation divided by
the number of proposals. -/
theorem sum_P_psi (n : ℕ) (f : DyckWordN n → ℝ) :
    ∑ x, ∑ y, (P n x y : ℝ) * psi (f x) (f y)
      = (∑ x, ∑ y, if Adj n x y then psi (f x) (f y) else 0) / (numPairs n : ℝ) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    have hpsi : psi (f x) (f x) = 0 := by unfold psi; ring
    have hadj : ¬ Adj n x x := fun h => h.1 rfl
    rw [hpsi, if_neg hadj, mul_zero, zero_div]
  · rw [P_eq_of_ne n hxy]
    by_cases hadj : Adj n x y
    · rw [if_pos hadj, if_pos hadj]; ring
    · rw [if_neg hadj, if_neg hadj]; ring

/-- **The algebraic form of the dissipation identity** (paper eq. `eq:dissipation`):
for every real vector `f`,
`∑_y (fP − f)(y) log f(y) = −½ ∑_{x,y} P(x,y) Ψ(f x, f y)`.
No positivity is needed: this is pure symmetry of `P` plus the fact that its
rows and columns sum to one. -/
theorem sum_Gen_mul_log (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    ∑ y, Gen n f y * Real.log (f y)
      = -(1 / 2) * ∑ x, ∑ y, (P n x y : ℝ) * psi (f x) (f y) := by
  have h1 : ∑ y, Gen n f y * Real.log (f y)
      = ∑ x, ∑ y, (P n x y : ℝ) * ((f x - f y) * Real.log (f y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : ∀ x, (P n x y : ℝ) * ((f x - f y) * Real.log (f y))
        = (f x * (P n x y : ℝ)) * Real.log (f y)
          - (P n x y : ℝ) * (f y * Real.log (f y)) := fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, sum_P_col_real n hn y, one_mul, Gen_apply]
    ring
  have h2 : (∑ x, ∑ y, (P n x y : ℝ) * ((f x - f y) * Real.log (f y)))
      = ∑ x, ∑ y, (P n x y : ℝ) * ((f y - f x) * Real.log (f x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [P_symm_real n y x]
  have h3 : (∑ x, ∑ y, (P n x y : ℝ) * ((f x - f y) * Real.log (f y)))
      + (∑ x, ∑ y, (P n x y : ℝ) * ((f y - f x) * Real.log (f x)))
      = -∑ x, ∑ y, (P n x y : ℝ) * psi (f x) (f y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by unfold psi; ring
  rw [h1]
  linarith [h2, h3]

/-- **The dissipation identity, algebraic form** (paper eq. `eq:dissipation`): with
`M = |Ω_n|` and `N_n` the number of proposals,
`∑_y (fP − f)(y) log f(y) = − M · D_n(f) / N_n`. -/
theorem sum_Gen_mul_log_eq_diss (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    ∑ y, Gen n f y * Real.log (f y)
      = -((Fintype.card (DyckWordN n) : ℝ) * diss n f) / (numPairs n : ℝ) := by
  have hM := card_pos_real n
  have hd : (∑ x, ∑ y, if Adj n x y then psi (f x) (f y) else 0)
      = 2 * (Fintype.card (DyckWordN n) : ℝ) * diss n f := by
    unfold diss
    field_simp
  rw [sum_Gen_mul_log n hn f, sum_P_psi n f, hd]
  ring

/-! ## §7  The forward equation and strict positivity -/

/-- **The forward (Kolmogorov) equation**: `d/dt (μ S_t) = (μ S_t)(P − I)`. -/
theorem hasDerivAt_contDist (n : ℕ) (μ : DyckWordN n → ℝ) (t : ℝ) (y : DyckWordN n) :
    HasDerivAt (fun s : ℝ => contDist n μ s y) (Gen n (contDist n μ t) y) t := by
  have hd := hasDerivAt_exp_smul_const' (Gen n) t
  set Ev : ((DyckWordN n → ℝ) →L[ℝ] (DyckWordN n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y : (DyckWordN n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (DyckWordN n → ℝ) μ) with hEv
  have heq1 : (fun s : ℝ => contDist n μ s y) = Ev ∘ (fun u : ℝ => exp (u • Gen n)) := rfl
  have heq2 : Ev (Gen n * exp (t • Gen n)) = Gen n (contDist n μ t) y := rfl
  rw [heq1, ← heq2]
  exact Ev.hasFDerivAt.comp_hasDerivAt t hd

/-- Constants are fixed by the semigroup. -/
lemma contDist_const (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (t : ℝ) :
    contDist n (fun _ => c) t = fun _ => c := by
  refine exp_apply_of_apply_eq_zero ?_
  have h : Gen n (fun _ => c) = 0 := by
    funext y
    rw [Gen_apply, Pi.zero_apply, ← Finset.mul_sum, sum_P_col_real n hn y, mul_one, sub_self]
  rw [ContinuousLinearMap.smul_apply, h, smul_zero]

/-- **Strict positivity** from a strictly positive start. -/
theorem contDist_pos (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 < μ x)
    {t : ℝ} (ht : 0 ≤ t) (y : DyckWordN n) : 0 < contDist n μ t y := by
  have hne : (univ : Finset (DyckWordN n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by exact_mod_cast card_pos_real n)
  obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image univ μ hne
  have hsplit : μ = (fun _ => μ x0) + (fun x => μ x - μ x0) := by
    funext x; simp
  have hlin : contDist n μ t y
      = contDist n (fun _ => μ x0) t y + contDist n (fun x => μ x - μ x0) t y := by
    unfold contDist
    conv_lhs => rw [hsplit]
    rw [map_add]
    rfl
  have h1 : contDist n (fun _ => μ x0) t y = μ x0 := by
    rw [contDist_const n hn]
  have h2 : 0 ≤ contDist n (fun x => μ x - μ x0) t y :=
    contDist_nonneg n _ (fun x => by linarith [hx0 x (Finset.mem_univ x)]) ht y
  rw [hlin, h1]
  linarith [hμ x0]

/-! ## §8  The dissipation identity in derivative form (paper eq. `eq:dissipation`) -/

/-- The density of `contDist n μ t` with respect to the uniform law. -/
noncomputable def contDens (n : ℕ) (μ : DyckWordN n → ℝ) (t : ℝ) : DyckWordN n → ℝ :=
  fun y => contDist n μ t y * (Fintype.card (DyckWordN n) : ℝ)

lemma Gen_mul_const (n : ℕ) (v : DyckWordN n → ℝ) (c : ℝ) (y : DyckWordN n) :
    Gen n (fun z => v z * c) y = (Gen n v y) * c := by
  have h : ∑ x, (v x * c) * (P n x y : ℝ) = (∑ x, v x * (P n x y : ℝ)) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Gen_apply, Gen_apply, h]
  ring

lemma hasDerivAt_contDens (n : ℕ) (μ : DyckWordN n → ℝ) (t : ℝ) (y : DyckWordN n) :
    HasDerivAt (fun s : ℝ => contDens n μ s y) (Gen n (contDens n μ t) y) t := by
  have he : Gen n (contDens n μ t) y
      = (Gen n (contDist n μ t) y) * (Fintype.card (DyckWordN n) : ℝ) :=
    Gen_mul_const n (contDist n μ t) _ y
  rw [he]
  exact (hasDerivAt_contDist n μ t y).mul_const _

lemma contDens_mass (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ) (hsum : ∑ x, μ x = 1)
    (s : ℝ) : ∑ y, contDens n μ s y = (Fintype.card (DyckWordN n) : ℝ) := by
  unfold contDens
  rw [← Finset.sum_mul, contDist_mass n hn μ s, hsum, one_mul]

lemma avgOn_contDens (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ) (hsum : ∑ x, μ x = 1)
    (s : ℝ) : avgOn n univ (contDens n μ s) = 1 := by
  unfold avgOn
  rw [Finset.card_univ, contDens_mass n hn μ hsum s]
  exact div_self (card_pos_real n).ne'

lemma ent_contDens (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ) (hsum : ∑ x, μ x = 1)
    (s : ℝ) : ent n (contDens n μ s)
      = (∑ y, contDens n μ s y * Real.log (contDens n μ s y))
        / (Fintype.card (DyckWordN n) : ℝ) := by
  unfold ent entOn
  rw [avgOn_contDens n hn μ hsum s, Real.log_one, mul_zero, sub_zero, avgOn,
    Finset.card_univ]

lemma contDens_pos (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 < μ x)
    {t : ℝ} (ht : 0 ≤ t) (y : DyckWordN n) : 0 < contDens n μ t y :=
  mul_pos (contDist_pos n hn μ hμ ht y) (card_pos_real n)

/-- **The dissipation identity** (paper eq. `eq:dissipation`), in derivative form:
along the continuous-time semigroup started from a strictly positive law,
`−(d/dt) H(f_t) = D_n(f_t) / N_n`. -/
theorem hasDerivAt_ent_contDens (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ)
    (hμ : ∀ x, 0 < μ x) (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => ent n (contDens n μ s))
      (-(diss n (contDens n μ t)) / (numPairs n : ℝ)) t := by
  have hM := card_pos_real n
  have hfun : (fun s : ℝ => ent n (contDens n μ s))
      = fun s : ℝ => (∑ y, contDens n μ s y * Real.log (contDens n μ s y))
          / (Fintype.card (DyckWordN n) : ℝ) := by
    funext s
    exact ent_contDens n hn μ hsum s
  rw [hfun]
  have hterm : ∀ y : DyckWordN n,
      HasDerivAt (fun s : ℝ => contDens n μ s y * Real.log (contDens n μ s y))
        (Gen n (contDens n μ t) y * Real.log (contDens n μ t y)
          + Gen n (contDens n μ t) y) t := by
    intro y
    have hg := hasDerivAt_contDens n μ t y
    have hne : contDens n μ t y ≠ 0 := (contDens_pos n hn μ hμ ht y).ne'
    have h := hg.mul (hg.log hne)
    have e : contDens n μ t y * (Gen n (contDens n μ t) y / contDens n μ t y)
        = Gen n (contDens n μ t) y := by
      field_simp
    rw [e] at h
    exact h
  have hs0 := HasDerivAt.sum (fun y (_ : y ∈ (univ : Finset (DyckWordN n))) => hterm y)
  have hfe : (∑ i ∈ (univ : Finset (DyckWordN n)),
        fun s : ℝ => contDens n μ s i * Real.log (contDens n μ s i))
      = fun s : ℝ => ∑ y, contDens n μ s y * Real.log (contDens n μ s y) := by
    funext s
    rw [Finset.sum_apply]
  rw [hfe] at hs0
  have hs : HasDerivAt
      (fun s : ℝ => ∑ y, contDens n μ s y * Real.log (contDens n μ s y))
      (∑ y, (Gen n (contDens n μ t) y * Real.log (contDens n μ t y)
        + Gen n (contDens n μ t) y)) t := hs0
  have hdiv := hs.div_const (Fintype.card (DyckWordN n) : ℝ)
  have hzero : ∑ y, Gen n (contDens n μ t) y = 0 := by
    have h := massL_Gen n hn (contDens n μ t)
    simpa using h
  have e1 : ∑ y, (Gen n (contDens n μ t) y * Real.log (contDens n μ t y)
      + Gen n (contDens n μ t) y)
      = -((Fintype.card (DyckWordN n) : ℝ) * diss n (contDens n μ t))
        / (numPairs n : ℝ) := by
    rw [Finset.sum_add_distrib, sum_Gen_mul_log_eq_diss n hn (contDens n μ t), hzero,
      add_zero]
  have e2 : (-(diss n (contDens n μ t)) / (numPairs n : ℝ))
      = (∑ y, (Gen n (contDens n μ t) y * Real.log (contDens n μ t y)
          + Gen n (contDens n μ t) y)) / (Fintype.card (DyckWordN n) : ℝ) := by
    rw [e1]
    field_simp
  rw [e2]
  exact hdiv

/-! ## §9  A scalar Grönwall estimate -/

/-- If `H' ≤ −a(H − K)` on `[0,∞)`, then `H` decays exponentially towards `K`.
Proved by the integrating factor `e^{at}(H − K)`, which is antitone. -/
lemma exp_decay_of_deriv_le {H D : ℝ → ℝ} {a K : ℝ}
    (hH : ∀ s : ℝ, 0 ≤ s → HasDerivAt H (D s) s)
    (hle : ∀ s : ℝ, 0 ≤ s → D s ≤ -a * (H s - K))
    {t : ℝ} (ht : 0 ≤ t) :
    H t - K ≤ Real.exp (-(a * t)) * (H 0 - K) := by
  set g : ℝ → ℝ := fun s => Real.exp (a * s) * (H s - K) with hgdef
  have hgd : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt g (Real.exp (a * s) * (a * (H s - K) + D s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (a * u)) (Real.exp (a * s) * a) s := by
      simpa using (((hasDerivAt_id s).const_mul a).exp)
    have h2 : HasDerivAt (fun u : ℝ => H u - K) (D s) s := (hH s hs).sub_const K
    have h3 := h1.mul h2
    have e : Real.exp (a * s) * a * (H s - K) + Real.exp (a * s) * D s
        = Real.exp (a * s) * (a * (H s - K) + D s) := by ring
    rw [e] at h3
    exact h3
  have hanti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      exact ((hgd s (Set.mem_Ici.mp hs)).continuousAt).continuousWithinAt
    · rw [interior_Ici]
      intro s hs
      exact ((hgd s (le_of_lt (Set.mem_Ioi.mp hs))).differentiableAt).differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hs0 : (0 : ℝ) ≤ s := le_of_lt (Set.mem_Ioi.mp hs)
      rw [(hgd s hs0).deriv]
      have hkey : a * (H s - K) + D s ≤ 0 := by linarith [hle s hs0]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hkey
  have hgt : g t ≤ g 0 :=
    hanti (Set.left_mem_Ici) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = H 0 - K := by
    rw [hgdef]
    simp
  have hexp : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hmul : Real.exp (-(a * t)) * (g t) ≤ Real.exp (-(a * t)) * (H 0 - K) := by
    rw [← hg0]
    exact mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
  have hlhs : Real.exp (-(a * t)) * (g t) = H t - K := by
    rw [hgdef]
    calc Real.exp (-(a * t)) * (Real.exp (a * t) * (H t - K))
        = (Real.exp (-(a * t)) * Real.exp (a * t)) * (H t - K) := by ring
      _ = H t - K := by rw [hexp, one_mul]
  linarith [hmul, hlhs]

/-! ## §10  Entropy decay along the semigroup (paper §`sec:mixing`, up to `eq:T1`) -/

lemma numPairs_real (n : ℕ) (hn : 1 ≤ n) :
    ((numPairs n : ℕ) : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
  have h := numPairs_cast n hn
  exact_mod_cast h

/-- **Exponential entropy decay** (paper §`sec:mixing`, the estimate before
`eq:T1`).  Under the defective MLSI at `n`, the entropy of the continuous-time
law started from a strictly positive initial law decays exponentially, at rate
`1/(32(2n−1))`, towards the defect level `32 C₁ log(en)`. -/
theorem ent_contDens_decay (n : ℕ) (hn : 1 ≤ n) (C₁ : ℝ)
    (hmlsi : ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f)
    (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 < μ x) (hsum : ∑ x, μ x = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ent n (contDens n μ t)
      ≤ 32 * C₁ * Real.log (Real.exp 1 * n)
        + Real.exp (-(1 / (32 * (2 * (n : ℝ) - 1)) * t))
          * (ent n (contDens n μ 0) - 32 * C₁ * Real.log (Real.exp 1 * n)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hN := numPairs_real n hn
  have hNpos : (0 : ℝ) < ((numPairs n : ℕ) : ℝ) := by rw [hN]; positivity
  set L : ℝ := Real.log (Real.exp 1 * (n : ℝ)) with hLdef
  have hderiv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun u : ℝ => ent n (contDens n μ u))
        ((fun u : ℝ => -(diss n (contDens n μ u)) / ((numPairs n : ℕ) : ℝ)) s) s := by
    intro s hs
    exact hasDerivAt_ent_contDens n hn μ hμ hsum hs
  have hbound : ∀ s : ℝ, 0 ≤ s →
      (fun u : ℝ => -(diss n (contDens n μ u)) / ((numPairs n : ℕ) : ℝ)) s
        ≤ -(1 / (32 * (2 * (n : ℝ) - 1)))
          * ((fun u : ℝ => ent n (contDens n μ u)) s - 32 * C₁ * L) := by
    intro s hs
    have hmls := hmlsi (contDens n μ s) (fun x => contDens_pos n hn μ hμ hs x)
      (avgOn_contDens n hn μ hsum s)
    have hstep : -(diss n (contDens n μ s))
        ≤ -((n : ℝ) / 32 * ent n (contDens n μ s) - C₁ * n * L) := by
      simp only [hLdef] at hmls ⊢
      linarith
    have hdiv := div_le_div_right_aux hNpos hstep
    have heq : -((n : ℝ) / 32 * ent n (contDens n μ s) - C₁ * (n : ℝ) * L)
          / ((numPairs n : ℕ) : ℝ)
        = -(1 / (32 * (2 * (n : ℝ) - 1))) * (ent n (contDens n μ s) - 32 * C₁ * L) := by
      rw [hN]
      field_simp
    simp only []
    linarith [hdiv, heq.le, heq.ge]
  have h := exp_decay_of_deriv_le (H := fun u : ℝ => ent n (contDens n μ u))
    (D := fun u : ℝ => -(diss n (contDens n μ u)) / ((numPairs n : ℕ) : ℝ))
    (a := 1 / (32 * (2 * (n : ℝ) - 1))) (K := 32 * C₁ * L) hderiv hbound ht
  linarith [h]

/-- **The entropy-decay time `T₁`** (paper eq. `eq:T1`).  Under the defective
MLSI at `n`, from any strictly positive start the entropy drops to
`(32 C₁ + 1) log(en)` by time `T₁ = 32(2n−1) log(2n) ≤ 64 n log(en)`. -/
theorem ent_le_after_time (n : ℕ) (hn : 2 ≤ n) (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hmlsi : ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f)
    (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 < μ x) (hsum : ∑ x, μ x = 1) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ 64 * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ∧
      ent n (contDens n μ T)
        ≤ (32 * C₁ + 1) * Real.log (Real.exp 1 * (n : ℝ)) := by
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  set L : ℝ := Real.log (Real.exp 1 * (n : ℝ)) with hLdef
  have hL1 : 1 ≤ L := one_le_log_en n hn
  have hlog2n : 0 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_nonneg (by linarith)
  refine ⟨32 * (2 * (n : ℝ) - 1) * Real.log (2 * (n : ℝ)), by positivity, ?_, ?_⟩
  · -- `T ≤ 64 n log(en)`
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hmono : Real.log (2 * (n : ℝ)) ≤ L := by
      rw [hLdef]
      exact Real.log_le_log (by linarith) (by nlinarith)
    nlinarith [hlog2n, hmono, hnR]
  · -- the entropy bound at that time
    set T : ℝ := 32 * (2 * (n : ℝ) - 1) * Real.log (2 * (n : ℝ)) with hTdef
    have hT0 : 0 ≤ T := by rw [hTdef]; positivity
    have hdec := ent_contDens_decay n hn1 C₁ hmlsi μ hμ hsum hT0
    have haT : 1 / (32 * (2 * (n : ℝ) - 1)) * T = Real.log (2 * (n : ℝ)) := by
      rw [hTdef]
      field_simp
    have hexpT : Real.exp (-(1 / (32 * (2 * (n : ℝ) - 1)) * T)) = (2 * (n : ℝ))⁻¹ := by
      rw [haT, Real.exp_neg, Real.exp_log h2npos]
    have hH0 : ent n (contDens n μ 0) ≤ 2 * (n : ℝ) := by
      have h := UpperAssembly.ent_le n (contDens n μ 0)
        (fun x => contDens_pos n hn1 μ hμ le_rfl x)
        (avgOn_contDens n hn1 μ hsum 0)
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      nlinarith [hnR]
    have hK0 : 0 ≤ 32 * C₁ * L := by positivity
    have hstep : Real.exp (-(1 / (32 * (2 * (n : ℝ) - 1)) * T))
        * (ent n (contDens n μ 0) - 32 * C₁ * L) ≤ 1 := by
      rw [hexpT]
      have hle : ent n (contDens n μ 0) - 32 * C₁ * L ≤ 2 * (n : ℝ) := by linarith
      have hinv : (0 : ℝ) ≤ (2 * (n : ℝ))⁻¹ := by positivity
      have := mul_le_mul_of_nonneg_left hle hinv
      rw [inv_mul_cancel₀ (ne_of_gt h2npos)] at this
      exact this
    calc ent n (contDens n μ T)
        ≤ 32 * C₁ * L
          + Real.exp (-(1 / (32 * (2 * (n : ℝ) - 1)) * T))
            * (ent n (contDens n μ 0) - 32 * C₁ * L) := hdec
      _ ≤ 32 * C₁ * L + 1 := by linarith
      _ ≤ (32 * C₁ + 1) * L := by nlinarith [hL1, hC₁]

/-! ## §11  The Dirichlet form and the `χ²` contraction

Paper, "Completion with a Spectral Bound".

The `L²(π)`-contraction is obtained here from the same Grönwall estimate as the
entropy decay, applied to `V(t) = ∑_x (f_t(x) − 1)²`; no spectral theorem is
needed. -/

/-- Quadratic form identity: `∑_y (fP − f)(y) f(y) = −½ ∑_{x,y} P(x,y)(f x − f y)²`. -/
theorem sum_Gen_mul_self (n : ℕ) (hn : 1 ≤ n) (v : DyckWordN n → ℝ) :
    ∑ y, Gen n v y * v y = -(1 / 2) * ∑ x, ∑ y, (P n x y : ℝ) * (v x - v y) ^ 2 := by
  have h1 : ∑ y, Gen n v y * v y
      = ∑ x, ∑ y, (P n x y : ℝ) * ((v x - v y) * v y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : ∀ x, (P n x y : ℝ) * ((v x - v y) * v y)
        = (v x * (P n x y : ℝ)) * v y - (P n x y : ℝ) * (v y * v y) := fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, sum_P_col_real n hn y, one_mul, Gen_apply]
    ring
  have h2 : (∑ x, ∑ y, (P n x y : ℝ) * ((v x - v y) * v y))
      = ∑ x, ∑ y, (P n x y : ℝ) * ((v y - v x) * v x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [P_symm_real n y x]
  have h3 : (∑ x, ∑ y, (P n x y : ℝ) * ((v x - v y) * v y))
      + (∑ x, ∑ y, (P n x y : ℝ) * ((v y - v x) * v x))
      = -∑ x, ∑ y, (P n x y : ℝ) * (v x - v y) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h1]
  linarith [h2, h3]

/-- The `P`-weighted Dirichlet form is the edge-counted one divided by `N_n`. -/
theorem sum_P_sq (n : ℕ) (v : DyckWordN n → ℝ) :
    ∑ x, ∑ y, (P n x y : ℝ) * (v x - v y) ^ 2
      = (∑ x, ∑ y, if Adj n x y then (v x - v y) ^ 2 else 0) / (numPairs n : ℝ) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    have hadj : ¬ Adj n x x := fun h => h.1 rfl
    rw [if_neg hadj, sub_self]
    simp
  · rw [P_eq_of_ne n hxy]
    by_cases hadj : Adj n x y
    · rw [if_pos hadj, if_pos hadj]; ring
    · rw [if_neg hadj, if_neg hadj]; ring

/-- `Adj` is the adjacency predicate spelled out in the gap hypothesis `hgap` below. -/
lemma sum_adj_eq (n : ℕ) (F : DyckWordN n → DyckWordN n → ℝ) :
    (∑ x, ∑ y, if Adj n x y then F x y else 0)
      = ∑ x, ∑ y, if (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) then F x y else 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : Adj n x y
  · have h' : x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y := h
    rw [if_pos h, if_pos h']
  · have h' : ¬ (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) := h
    rw [if_neg h, if_neg h']

lemma Gen_sub_one (n : ℕ) (hn : 1 ≤ n) (v : DyckWordN n → ℝ) (y : DyckWordN n) :
    Gen n (fun z => v z - 1) y = Gen n v y := by
  have h : ∑ x, (v x - 1) * (P n x y : ℝ)
      = (∑ x, v x * (P n x y : ℝ)) - ∑ x, (P n x y : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Gen_apply, Gen_apply, h, sum_P_col_real n hn y]
  ring

/-- **The `χ²`-contraction** (paper, "Completion with a Spectral Bound", after `eq:lambdan`):
under the spectral-gap bound `gap(L_n) ≥ n/45` (hypothesis `hgap`),
`χ²(μ S_t ‖ π) ≤ e^{−2λ_n t} χ²(μ ‖ π)` with
`λ_n = 1/(45(2n−1))`.  Here `χ²` is written as `M · ∑_x (f(x) − 1)²/M`, i.e.
the unnormalized sum `∑_x (f(x) − 1)²`, so the statement is exactly the
contraction of `χ²` by the factor `e^{−2λ_n t}`. -/
theorem chiSq_contraction (n : ℕ) (hn : 1 ≤ n)
    (hgap : ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
      (n : ℝ) / 45 * ∑ x, f x ^ 2 ≤
        ∑ x, ∑ y, if (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) then
          (f x - f y) ^ 2 / 2 else 0)
    (μ : DyckWordN n → ℝ) (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ y, (contDens n μ t y - 1) ^ 2
      ≤ Real.exp (-(2 / (45 * (2 * (n : ℝ) - 1)) * t))
        * ∑ y, (contDens n μ 0 y - 1) ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hN := numPairs_real n hn
  have hNpos : (0 : ℝ) < ((numPairs n : ℕ) : ℝ) := by rw [hN]; positivity
  have hderiv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun u : ℝ => ∑ y, (contDens n μ u y - 1) ^ 2)
        ((fun u : ℝ => ∑ y, 2 * (contDens n μ u y - 1)
          * Gen n (contDens n μ u) y) s) s := by
    intro s _
    have hterm : ∀ y : DyckWordN n,
        HasDerivAt (fun u : ℝ => (contDens n μ u y - 1) ^ 2)
          (2 * (contDens n μ s y - 1) * Gen n (contDens n μ s) y) s := by
      intro y
      have hb := (hasDerivAt_contDens n μ s y).sub_const 1
      have h := hb.mul hb
      have e : Gen n (contDens n μ s) y * (contDens n μ s y - 1)
          + (contDens n μ s y - 1) * Gen n (contDens n μ s) y
          = 2 * (contDens n μ s y - 1) * Gen n (contDens n μ s) y := by ring
      rw [e] at h
      have hfun : (fun u : ℝ => (contDens n μ u y - 1) ^ 2)
          = fun u : ℝ => (contDens n μ u y - 1) * (contDens n μ u y - 1) := by
        funext u
        ring
      rw [hfun]
      exact h
    have hs0 := HasDerivAt.sum (fun y (_ : y ∈ (univ : Finset (DyckWordN n))) => hterm y)
    have hfe : (∑ i ∈ (univ : Finset (DyckWordN n)),
          fun u : ℝ => (contDens n μ u i - 1) ^ 2)
        = fun u : ℝ => ∑ y, (contDens n μ u y - 1) ^ 2 := by
      funext u
      rw [Finset.sum_apply]
    rw [hfe] at hs0
    exact hs0
  have hbound : ∀ s : ℝ, 0 ≤ s →
      (fun u : ℝ => ∑ y, 2 * (contDens n μ u y - 1) * Gen n (contDens n μ u) y) s
        ≤ -(2 / (45 * (2 * (n : ℝ) - 1)))
          * ((fun u : ℝ => ∑ y, (contDens n μ u y - 1) ^ 2) s - 0) := by
    intro s _
    simp only [sub_zero]
    set g : DyckWordN n → ℝ := fun z => contDens n μ s z - 1 with hgdef
    have hg0 : ∑ y, g y = 0 := by
      rw [hgdef, Finset.sum_sub_distrib, contDens_mass n hn μ hsum s, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, sub_self]
    have hGg : ∀ y, Gen n (contDens n μ s) y = Gen n g y := fun y =>
      (Gen_sub_one n hn (contDens n μ s) y).symm
    have hlhs : (∑ y, 2 * (contDens n μ s y - 1) * Gen n (contDens n μ s) y)
        = 2 * ∑ y, Gen n g y * g y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hGg y, hgdef]; ring
    have hE : (∑ x, ∑ y, if Adj n x y then ((g x - g y) ^ 2 / 2) else 0)
        = (∑ x, ∑ y, if Adj n x y then (g x - g y) ^ 2 else 0) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : Adj n x y
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, zero_div]
    have hgapg := hgap g hg0
    rw [← sum_adj_eq n (fun x y => (g x - g y) ^ 2 / 2), hE] at hgapg
    have hquad : ∑ y, Gen n g y * g y
        = -(1 / 2) * ((∑ x, ∑ y, if Adj n x y then (g x - g y) ^ 2 else 0)
          / ((numPairs n : ℕ) : ℝ)) := by
      rw [sum_Gen_mul_self n hn g, sum_P_sq n g]
    have hfinal : 2 * ∑ y, Gen n g y * g y
        ≤ -(2 / (45 * (2 * (n : ℝ) - 1))) * ∑ y, g y ^ 2 := by
      rw [hquad]
      have hE2 : (n : ℝ) / 45 * (∑ x, g x ^ 2) * 2
          ≤ ∑ x, ∑ y, if Adj n x y then (g x - g y) ^ 2 else 0 := by linarith
      have hdiv := div_le_div_right_aux hNpos hE2
      have heq : ((n : ℝ) / 45 * (∑ x, g x ^ 2) * 2) / ((numPairs n : ℕ) : ℝ)
          = (2 / (45 * (2 * (n : ℝ) - 1))) * ∑ x, g x ^ 2 := by
        rw [hN]
        field_simp
      rw [heq] at hdiv
      linarith
    rw [hlhs]
    exact hfinal
  have h := exp_decay_of_deriv_le
    (H := fun u : ℝ => ∑ y, (contDens n μ u y - 1) ^ 2)
    (D := fun u : ℝ => ∑ y, 2 * (contDens n μ u y - 1) * Gen n (contDens n μ u) y)
    (a := 2 / (45 * (2 * (n : ℝ) - 1))) (K := 0) hderiv hbound ht
  simpa using h

/-! ## §12  From `χ²` to total variation -/

/-- Total-variation distance between real vectors (the real-valued version of
`DyckCert.tvDist`). -/
noncomputable def tvR (n : ℕ) (μ ν : DyckWordN n → ℝ) : ℝ :=
  (∑ x, |μ x - ν x|) / 2

/-- `‖μ_t − π‖_TV ≤ ½ χ(μ_t ‖ π)`, in squared form (Cauchy–Schwarz). -/
theorem tvR_sq_le_chiSq (n : ℕ) (μ : DyckWordN n → ℝ) (t : ℝ) :
    (2 * tvR n (contDist n μ t) (piR n)) ^ 2
      ≤ (∑ y, (contDens n μ t y - 1) ^ 2) / (Fintype.card (DyckWordN n) : ℝ) := by
  have hM := card_pos_real n
  have hdiff : ∀ y, contDist n μ t y - piR n y
      = (contDens n μ t y - 1) / (Fintype.card (DyckWordN n) : ℝ) := by
    intro y
    rw [piR_apply, contDens]
    field_simp
  have h1 : (2 * tvR n (contDist n μ t) (piR n))
      = (∑ y, |contDens n μ t y - 1|) / (Fintype.card (DyckWordN n) : ℝ) := by
    unfold tvR
    have habs : ∀ y : DyckWordN n, |contDist n μ t y - piR n y|
        = |contDens n μ t y - 1| / (Fintype.card (DyckWordN n) : ℝ) := by
      intro y
      rw [hdiff y, abs_div, abs_of_pos hM]
    rw [Finset.sum_congr rfl (fun y _ => habs y), ← Finset.sum_div]
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (DyckWordN n)))
    (f := fun y => |contDens n μ t y - 1|)
  rw [Finset.card_univ] at hcs
  have hsq : ∀ y : DyckWordN n, |contDens n μ t y - 1| ^ 2
      = (contDens n μ t y - 1) ^ 2 := fun y => sq_abs _
  rw [Finset.sum_congr rfl (fun y _ => hsq y)] at hcs
  rw [h1, div_pow, div_le_div_iff₀ (by positivity) hM]
  have hmul := mul_le_mul_of_nonneg_right hcs hM.le
  nlinarith [hmul, hM]

/-- **The spectral finish** (paper, "Completion with a Spectral Bound"), in squared form:
from any start,
`‖μ S_t − π‖²_TV ≤ ¼ e^{−2λ_n t} χ²(μ ‖ π)` with `λ_n = 1/(45(2n−1))`. -/
theorem tvR_sq_le_of_gap (n : ℕ) (hn : 1 ≤ n)
    (hgap : ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
      (n : ℝ) / 45 * ∑ x, f x ^ 2 ≤
        ∑ x, ∑ y, if (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) then
          (f x - f y) ^ 2 / 2 else 0)
    (μ : DyckWordN n → ℝ) (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 ≤ t) :
    (2 * tvR n (contDist n μ t) (piR n)) ^ 2
      ≤ Real.exp (-(2 / (45 * (2 * (n : ℝ) - 1)) * t))
        * ((∑ y, (contDens n μ 0 y - 1) ^ 2) / (Fintype.card (DyckWordN n) : ℝ)) := by
  have hM := card_pos_real n
  have h1 := tvR_sq_le_chiSq n μ t
  have h2 := chiSq_contraction n hn hgap μ hsum ht
  have h3 : (∑ y, (contDens n μ t y - 1) ^ 2) / (Fintype.card (DyckWordN n) : ℝ)
      ≤ (Real.exp (-(2 / (45 * (2 * (n : ℝ) - 1)) * t))
          * ∑ y, (contDens n μ 0 y - 1) ^ 2) / (Fintype.card (DyckWordN n) : ℝ) :=
    div_le_div_right_aux hM h2
  calc (2 * tvR n (contDist n μ t) (piR n)) ^ 2
      ≤ (∑ y, (contDens n μ t y - 1) ^ 2) / (Fintype.card (DyckWordN n) : ℝ) := h1
    _ ≤ (Real.exp (-(2 / (45 * (2 * (n : ℝ) - 1)) * t))
          * ∑ y, (contDens n μ 0 y - 1) ^ 2) / (Fintype.card (DyckWordN n) : ℝ) := h3
    _ = Real.exp (-(2 / (45 * (2 * (n : ℝ) - 1)) * t))
          * ((∑ y, (contDens n μ 0 y - 1) ^ 2)
            / (Fintype.card (DyckWordN n) : ℝ)) := by ring

end SectionTwelve
end DyckCert
