/-
An abstract one-step spectral bound for a "nearest-neighbour" pair
of keys, by a Chen-type (Hardy / weighted Cauchy–Schwarz) argument.

Setting: two keys `I J : DyckWordN n → ℕ` with `J ∈ {I, I+1}` (for us `I`, `J` are the
numbers of up-steps before cuts `k` and `k+1`).  The energy
`∑ (ψ(J) − E[ψ(J) | I])²` is a nearest-neighbour Dirichlet form in `J` with edge weights
`c_m = N⁺_m N⁻_m / ν_m`.  If an increasing `φ` satisfies the flux inequality
`λ ∑_{J > m} φ(J) ≤ c_m (φ(m+1) − φ(m))`, then the energy dominates `λ` times the
variance.  The one-step bound of `OneStep.lean` uses this in place of the paper's
Lipschitz-seminorm argument in the proof of `eq:allcutcorr` (only the degree-one
eigenfunction `z = h(h+2)` is needed).
-/
import Dyckcert.SpectralGap.AllCutFrame.Basic
namespace DyckCert
namespace ACF

open Finset

variable {n : ℕ}

section Keys

variable (I J : DyckWordN n → ℕ)

/-- `ν_m = #{I = m}`. -/
noncomputable def nuK (m : ℕ) : ℝ := ((univ.filter fun x : DyckWordN n => I x = m).card : ℝ)

/-- `N⁺_m = #{I = m, J = m + 1}`. -/
noncomputable def npK (m : ℕ) : ℝ :=
  ((univ.filter fun x : DyckWordN n => I x = m ∧ J x = m + 1).card : ℝ)

/-- `N⁻_m = #{I = m, J = m}`. -/
noncomputable def nmK (m : ℕ) : ℝ :=
  ((univ.filter fun x : DyckWordN n => I x = m ∧ J x = m).card : ℝ)

/-- Edge weight `c_m = N⁺_m N⁻_m / ν_m`. -/
noncomputable def cwK (m : ℕ) : ℝ := npK I J m * nmK I J m / nuK I m

lemma npK_nonneg (m : ℕ) : 0 ≤ npK I J m := Nat.cast_nonneg _
lemma nmK_nonneg (m : ℕ) : 0 ≤ nmK I J m := Nat.cast_nonneg _
lemma nuK_nonneg (m : ℕ) : 0 ≤ nuK I m := Nat.cast_nonneg _

lemma cwK_nonneg (m : ℕ) : 0 ≤ cwK I J m := by
  unfold cwK npK nmK nuK
  positivity

variable {I J}

lemma nuK_eq (hIJ : ∀ x, J x = I x ∨ J x = I x + 1) (m : ℕ) :
    nuK I m = npK I J m + nmK I J m := by
  unfold nuK npK nmK
  have hset : univ.filter (fun x : DyckWordN n => I x = m)
      = univ.filter (fun x : DyckWordN n => I x = m ∧ J x = m + 1) ∪
        univ.filter (fun x : DyckWordN n => I x = m ∧ J x = m) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases hIJ x with h' | h'
      · right; exact ⟨h, by omega⟩
      · left; exact ⟨h, by omega⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint (univ.filter (fun x : DyckWordN n => I x = m ∧ J x = m + 1))
      (univ.filter (fun x : DyckWordN n => I x = m ∧ J x = m)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj, Nat.cast_add]

/-- Sum of `ψ(J)` over the fibre `I = m`. -/
lemma fiber_sum (hIJ : ∀ x, J x = I x ∨ J x = I x + 1) (ψ : ℕ → ℝ) (m : ℕ) :
    ∑ x ∈ univ.filter (fun x : DyckWordN n => I x = m), ψ (J x)
      = npK I J m * ψ (m + 1) + nmK I J m * ψ m := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x : DyckWordN n => J x = m + 1),
    Finset.filter_filter, Finset.filter_filter]
  have e1 : ∑ x ∈ univ.filter (fun x : DyckWordN n => I x = m ∧ J x = m + 1), ψ (J x)
      = npK I J m * ψ (m + 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => ψ (m + 1)), Finset.sum_const, nsmul_eq_mul]
    · rfl
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx.2]
  have e2 : ∑ x ∈ univ.filter (fun x : DyckWordN n => I x = m ∧ ¬ J x = m + 1), ψ (J x)
      = nmK I J m * ψ m := by
    have hset : univ.filter (fun x : DyckWordN n => I x = m ∧ ¬ J x = m + 1)
        = univ.filter (fun x : DyckWordN n => I x = m ∧ J x = m) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; rcases hIJ x with h | h <;> omega
      · rintro ⟨h1, h2⟩; omega
    rw [hset, Finset.sum_congr rfl (g := fun _ => ψ m), Finset.sum_const, nsmul_eq_mul]
    · rfl
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx.2]
  rw [e1, e2]

lemma condAvg_I (hIJ : ∀ x, J x = I x ∨ J x = I x + 1) (ψ : ℕ → ℝ) (x : DyckWordN n) :
    condAvg n I (fun y => ψ (J y)) x
      = (npK I J (I x) * ψ (I x + 1) + nmK I J (I x) * ψ (I x)) / nuK I (I x) := by
  simp only [condAvg, avgOn]
  rw [fiber_sum hIJ ψ (I x)]
  rfl

/-- **The energy is a nearest-neighbour Dirichlet form.** -/
lemma energy_eq (hIJ : ∀ x, J x = I x ∨ J x = I x + 1) (D : ℕ) (hD : ∀ x, J x ≤ D)
    (ψ : ℕ → ℝ) :
    ∑ x, (ψ (J x) - condAvg n I (fun y => ψ (J y)) x) ^ 2
      = ∑ m ∈ range (D + 1), cwK I J m * (ψ (m + 1) - ψ m) ^ 2 := by
  have hmaps : ∀ x ∈ (univ : Finset (DyckWordN n)), I x ∈ range (D + 1) := by
    intro x _
    have := hD x
    rw [Finset.mem_range]
    rcases hIJ x with h | h <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc : ∀ x ∈ univ.filter (fun x : DyckWordN n => I x = m),
      (ψ (J x) - condAvg n I (fun y => ψ (J y)) x) ^ 2
        = (ψ (J x) - (npK I J m * ψ (m + 1) + nmK I J m * ψ m) / nuK I m) ^ 2 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [condAvg_I hIJ ψ x, hx]
  rw [Finset.sum_congr rfl hc]
  -- now a sum of a function of `J` over the fibre
  have := fiber_sum hIJ
    (fun j => (ψ j - (npK I J m * ψ (m + 1) + nmK I J m * ψ m) / nuK I m) ^ 2) m
  rw [this]
  unfold cwK
  rw [nuK_eq hIJ m]
  have a := npK_nonneg I J m
  have b := nmK_nonneg I J m
  rcases (add_nonneg a b).lt_or_eq with hpos | hz
  · field_simp
    ring
  · have h1 : npK I J m = 0 := by linarith
    have h2 : nmK I J m = 0 := by linarith
    rw [h1, h2]
    simp

end Keys

/-- Tail sum `T_m = ∑_{J > m} φ(J)`. -/
noncomputable def tailK (J : DyckWordN n → ℕ) (φ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ x, if m < J x then φ (J x) else 0

section Flux

variable {I J : DyckWordN n → ℕ}

lemma sum_ind_mul (p : DyckWordN n → Prop) [DecidablePred p] (g : DyckWordN n → ℝ) :
    ∑ x, (if p x then (1 : ℝ) else 0) * g x = ∑ x ∈ univ.filter p, g x := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

/-- **Flux identity.**  If `E[E[φ(J) | I] | J] = κ φ(J)`, then
`(1 − κ) T_m = c_m (φ(m+1) − φ(m))`. -/
lemma flux_eq (hIJ : ∀ x, J x = I x ∨ J x = I x + 1) (φ : ℕ → ℝ) (κ : ℝ)
    (hκ : ∀ x, condAvg n J (condAvg n I (fun y => φ (J y))) x = κ * φ (J x)) (m : ℕ) :
    (1 - κ) * tailK J φ m = cwK I J m * (φ (m + 1) - φ m) := by
  set h := condAvg n I (fun y => φ (J y)) with hh
  set ind : DyckWordN n → ℝ := fun x => if m < J x then 1 else 0 with hind_def
  have hind : Meas J ind := by intro x y hxy; simp only [hind_def, hxy]
  have e1 : ∑ x, ind x * condAvg n J h x = ∑ x, ind x * h x := by
    rw [condAvg_selfAdj]
    exact Finset.sum_congr rfl fun x _ => by rw [condAvg_of_meas J hind x]
  have e2 : ∑ x, ind x * condAvg n J h x = κ * tailK J φ m := by
    unfold tailK
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hκ x]
    simp only [hind_def]
    split_ifs <;> ring
  set ind1 : DyckWordN n → ℝ := fun x => if m < I x then 1 else 0 with hind1_def
  set ind2 : DyckWordN n → ℝ := fun x => if I x = m ∧ J x = m + 1 then 1 else 0
    with hind2_def
  have hsplit : ∀ x, ind x = ind1 x + ind2 x := by
    intro x
    simp only [hind_def, hind1_def, hind2_def]
    rcases hIJ x with h' | h'
    · by_cases hc : m < I x
      · rw [if_pos (by omega), if_pos hc, if_neg (by omega)]; ring
      · rw [if_neg (by omega), if_neg hc, if_neg (by omega)]; ring
    · by_cases hc : m < I x
      · rw [if_pos (by omega), if_pos hc, if_neg (by omega)]; ring
      · by_cases hc' : I x = m
        · rw [if_pos (by omega), if_neg hc, if_pos (by omega)]; ring
        · rw [if_neg (by omega), if_neg hc, if_neg (by omega)]; ring
  have hind1 : Meas I ind1 := by intro x y hxy; simp only [hind1_def, hxy]
  have e3 : ∑ x, ind1 x * h x = ∑ x, ind1 x * φ (J x) := by
    have := sum_mul_meas I (fun y => φ (J y)) ind1 hind1
    rw [Finset.sum_congr rfl (fun x _ => mul_comm (ind1 x) (h x)), ← this]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  set avg := (npK I J m * φ (m + 1) + nmK I J m * φ m) / nuK I m with havg
  have e4 : ∑ x, ind2 x * h x = npK I J m * avg := by
    rw [hind2_def, sum_ind_mul (fun x => I x = m ∧ J x = m + 1) h]
    rw [Finset.sum_congr rfl (g := fun _ => avg), Finset.sum_const, nsmul_eq_mul]
    · rfl
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hh, condAvg_I hIJ φ x, hx.1]
  have e5 : tailK J φ m = ∑ x, ind1 x * φ (J x) + npK I J m * φ (m + 1) := by
    have : tailK J φ m = ∑ x, ind x * φ (J x) := by
      unfold tailK
      exact Finset.sum_congr rfl fun x _ => by simp only [hind_def]; split_ifs <;> ring
    rw [this, Finset.sum_congr rfl (fun x _ => by rw [hsplit x, add_mul]),
      Finset.sum_add_distrib, hind2_def, sum_ind_mul (fun x => I x = m ∧ J x = m + 1)]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => φ (m + 1)), Finset.sum_const, nsmul_eq_mul]
    · rfl
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx.2]
  have e6 : ∑ x, ind x * h x = ∑ x, ind1 x * h x + ∑ x, ind2 x * h x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hsplit x, add_mul]
  have key : (1 - κ) * tailK J φ m = npK I J m * φ (m + 1) - npK I J m * avg := by
    have : κ * tailK J φ m = ∑ x, ind1 x * φ (J x) + npK I J m * avg := by
      rw [← e2, e1, e6, e3, e4]
    linarith
  rw [key, havg]
  unfold cwK
  rw [nuK_eq hIJ m]
  have a := npK_nonneg I J m
  have b := nmK_nonneg I J m
  rcases (add_nonneg a b).lt_or_eq with hpos | hz
  · field_simp
    ring
  · have h1 : npK I J m = 0 := by linarith
    rw [h1]
    simp

end Flux

section ChenMain

variable {I J : DyckWordN n → ℕ}

/-- Lagrange's identity. -/
lemma pair_sum_eq (u : DyckWordN n → ℝ) :
    ∑ x, ∑ y, (u x - u y) ^ 2
      = 2 * ((Fintype.card (DyckWordN n) : ℝ) * ∑ x, u x ^ 2 - (∑ x, u x) ^ 2) := by
  have h : ∀ x y, (u x - u y) ^ 2 = u x ^ 2 + u y ^ 2 - 2 * (u x * u y) := by
    intros; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Only the ordered pairs `J x < J y` contribute (twice). -/
lemma pair_sum_lt (ψ : ℕ → ℝ) :
    ∑ x, ∑ y, (ψ (J x) - ψ (J y)) ^ 2
      = 2 * ∑ x, ∑ y, (if J x < J y then (ψ (J y) - ψ (J x)) ^ 2 else 0) := by
  have h : ∀ x y, (ψ (J x) - ψ (J y)) ^ 2
      = (if J x < J y then (ψ (J y) - ψ (J x)) ^ 2 else 0)
        + (if J y < J x then (ψ (J x) - ψ (J y)) ^ 2 else 0) := by
    intro x y
    rcases lt_trichotomy (J x) (J y) with h | h | h
    · rw [if_pos h, if_neg (by omega)]; ring
    · rw [if_neg (by omega), if_neg (by omega), h]; ring
    · rw [if_neg (by omega), if_pos h]; ring
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h x y))]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if J y < J x then (ψ (J x) - ψ (J y)) ^ 2 else 0)]
  ring

/-- Weighted Cauchy–Schwarz along the path from `J x` to `J y`. -/
lemma pair_cs (L D : ℕ) (hL : ∀ x, L ≤ J x) (hD : ∀ x, J x ≤ D) (φ ψ : ℕ → ℝ)
    (hmono : ∀ m, L ≤ m → m < D → φ m < φ (m + 1)) (x y : DyckWordN n) :
    (if J x < J y then (ψ (J y) - ψ (J x)) ^ 2 else 0)
      ≤ ∑ m ∈ Ico L D, (if J x ≤ m ∧ m < J y then
          (φ (J y) - φ (J x)) * ((ψ (m + 1) - ψ m) ^ 2 / (φ (m + 1) - φ m)) else 0) := by
  by_cases hxy : J x < J y
  · rw [if_pos hxy, ← Finset.sum_filter]
    have hset : (Ico L D).filter (fun m => J x ≤ m ∧ m < J y) = Ico (J x) (J y) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have := hL x; have := hD y
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro h; exact ⟨⟨by omega, by omega⟩, h⟩
    rw [hset, ← Finset.mul_sum]
    have hpos : ∀ m ∈ Ico (J x) (J y), 0 < φ (m + 1) - φ m := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have := hL x; have := hD y
      linarith [hmono m (by omega) (by omega)]
    have hcs := sq_sum_div_le_sum_sq_div (Ico (J x) (J y)) (fun m => ψ (m + 1) - ψ m) hpos
    rw [Finset.sum_Ico_sub ψ hxy.le, Finset.sum_Ico_sub φ hxy.le] at hcs
    have hφpos : 0 < φ (J y) - φ (J x) := by
      rw [← Finset.sum_Ico_sub φ hxy.le]
      exact Finset.sum_pos hpos ⟨J x, Finset.mem_Ico.mpr ⟨le_rfl, hxy⟩⟩
    rw [div_le_iff₀ hφpos] at hcs
    linarith
  · rw [if_neg hxy]
    apply Finset.sum_nonneg
    intro m _
    rw [if_neg (by omega)]

/-- The pair sum across the edge `m` is `|Ω| · T_m`. -/
lemma cross_sum_eq (φ : ℕ → ℝ) (hφ0 : ∑ x, φ (J x) = 0) (m : ℕ) :
    ∑ x, ∑ y, (if J x ≤ m ∧ m < J y then φ (J y) - φ (J x) else 0)
      = (Fintype.card (DyckWordN n) : ℝ) * tailK J φ m := by
  set a : DyckWordN n → ℝ := fun x => if J x ≤ m then 1 else 0 with ha
  set b : DyckWordN n → ℝ := fun y => if m < J y then 1 else 0 with hb
  have h : ∀ x y, (if J x ≤ m ∧ m < J y then φ (J y) - φ (J x) else 0)
      = a x * (b y * φ (J y)) - (a x * φ (J x)) * b y := by
    intro x y
    simp only [ha, hb]
    by_cases h1 : J x ≤ m <;> by_cases h2 : m < J y <;> simp [h1, h2]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hT : ∑ y, b y * φ (J y) = tailK J φ m := by
    unfold tailK
    exact Finset.sum_congr rfl fun y _ => by simp only [hb]; split_ifs <;> ring
  have hQ : ∑ x, a x * φ (J x) = - tailK J φ m := by
    have : ∑ x, a x * φ (J x) + ∑ y, b y * φ (J y) = 0 := by
      rw [← Finset.sum_add_distrib, ← hφ0]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ha, hb]
      by_cases h1 : J x ≤ m
      · rw [if_pos h1, if_neg (by omega)]; ring
      · rw [if_neg h1, if_pos (by omega)]; ring
    linarith
  have hAB : ∑ x, a x + ∑ y, b y = (Fintype.card (DyckWordN n) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ x, a x + b x = 1 := by
      intro x; simp only [ha, hb]
      by_cases h1 : J x ≤ m
      · rw [if_pos h1, if_neg (by omega)]; ring
      · rw [if_neg h1, if_pos (by omega)]; ring
    simp [this]
  rw [hT, hQ]
  have : (Fintype.card (DyckWordN n) : ℝ) * tailK J φ m
      = (∑ x, a x + ∑ y, b y) * tailK J φ m := by rw [hAB]
  rw [this]
  ring

/-- **Chen-type spectral bound** for a nearest-neighbour pair of keys. -/
theorem chen_bound (hIJ : ∀ x, J x = I x ∨ J x = I x + 1) (L D : ℕ) (hL : ∀ x, L ≤ J x)
    (hD : ∀ x, J x ≤ D) (φ : ℕ → ℝ) (hφ0 : ∑ x, φ (J x) = 0)
    (hmono : ∀ m, L ≤ m → m < D → φ m < φ (m + 1)) (lam : ℝ) (hlam : 0 ≤ lam)
    (hflux : ∀ m, L ≤ m → m < D → lam * tailK J φ m ≤ cwK I J m * (φ (m + 1) - φ m))
    (ψ : ℕ → ℝ) :
    lam * ((Fintype.card (DyckWordN n) : ℝ) * ∑ x, ψ (J x) ^ 2 - (∑ x, ψ (J x)) ^ 2)
      ≤ (Fintype.card (DyckWordN n) : ℝ) *
          ∑ x, (ψ (J x) - condAvg n I (fun y => ψ (J y)) x) ^ 2 := by
  set M := (Fintype.card (DyckWordN n) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set X : ℕ → ℝ := fun m => (ψ (m + 1) - ψ m) ^ 2 / (φ (m + 1) - φ m) with hX
  have h1 := pair_sum_eq (fun x => ψ (J x))
  have h2 := pair_sum_lt (J := J) ψ
  have h3 : ∑ x, ∑ y, (if J x < J y then (ψ (J y) - ψ (J x)) ^ 2 else 0)
      ≤ ∑ m ∈ Ico L D, X m * (M * tailK J φ m) := by
    calc _ ≤ ∑ x, ∑ y, ∑ m ∈ Ico L D, (if J x ≤ m ∧ m < J y then
            (φ (J y) - φ (J x)) * X m else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            pair_cs L D hL hD φ ψ hmono x y
      _ = ∑ m ∈ Ico L D, X m * ∑ x, ∑ y,
            (if J x ≤ m ∧ m < J y then φ (J y) - φ (J x) else 0) := by
          rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
      _ = _ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [cross_sum_eq φ hφ0 m]
  have h5 : lam * ∑ m ∈ Ico L D, X m * (M * tailK J φ m)
      ≤ M * ∑ m ∈ Ico L D, cwK I J m * (ψ (m + 1) - ψ m) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    have hd : 0 < φ (m + 1) - φ m := by linarith [hmono m hm.1 hm.2]
    have hXm : 0 ≤ X m := div_nonneg (sq_nonneg _) hd.le
    have hf := hflux m hm.1 hm.2
    have e : cwK I J m * (ψ (m + 1) - ψ m) ^ 2 = cwK I J m * (φ (m + 1) - φ m) * X m := by
      simp only [hX]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right hf (mul_nonneg hM0 hXm)
    nlinarith
  have h6 : ∑ m ∈ Ico L D, cwK I J m * (ψ (m + 1) - ψ m) ^ 2
      ≤ ∑ m ∈ range (D + 1), cwK I J m * (ψ (m + 1) - ψ m) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_range]; omega
    · intro m _ _
      exact mul_nonneg (cwK_nonneg I J m) (sq_nonneg _)
  rw [energy_eq hIJ D hD ψ]
  have h7 : lam * (M * ∑ x, ψ (J x) ^ 2 - (∑ x, ψ (J x)) ^ 2)
      = lam * ∑ x, ∑ y, (if J x < J y then (ψ (J y) - ψ (J x)) ^ 2 else 0) := by
    have : M * ∑ x, ψ (J x) ^ 2 - (∑ x, ψ (J x)) ^ 2
        = ∑ x, ∑ y, (if J x < J y then (ψ (J y) - ψ (J x)) ^ 2 else 0) := by
      linarith
    rw [this]
  rw [h7]
  calc lam * ∑ x, ∑ y, (if J x < J y then (ψ (J y) - ψ (J x)) ^ 2 else 0)
      ≤ lam * ∑ m ∈ Ico L D, X m * (M * tailK J φ m) := mul_le_mul_of_nonneg_left h3 hlam
    _ ≤ M * ∑ m ∈ Ico L D, cwK I J m * (ψ (m + 1) - ψ m) ^ 2 := h5
    _ ≤ M * ∑ m ∈ range (D + 1), cwK I J m * (ψ (m + 1) - ψ m) ^ 2 :=
        mul_le_mul_of_nonneg_left h6 hM0

end ChenMain

/-- **Abstract one-step bound.**  If `φ(J)` is a centred increasing eigenfunction of
`E[E[· | I] | J]` with eigenvalue `κ ≤ 1`, then `‖E[ψ(J) | I]‖² ≤ κ ‖ψ(J)‖²` for every
centred `ψ(J)`. -/
theorem one_step_abstract {I J : DyckWordN n → ℕ} (hIJ : ∀ x, J x = I x ∨ J x = I x + 1)
    (L D : ℕ) (hL : ∀ x, L ≤ J x) (hD : ∀ x, J x ≤ D) (φ : ℕ → ℝ)
    (hφ0 : ∑ x, φ (J x) = 0) (hmono : ∀ m, L ≤ m → m < D → φ m < φ (m + 1)) (κ : ℝ)
    (hκ1 : κ ≤ 1)
    (hκ : ∀ x, condAvg n J (condAvg n I (fun y => φ (J y))) x = κ * φ (J x))
    (ψ : ℕ → ℝ) (hψ0 : ∑ x, ψ (J x) = 0) :
    ∑ x, condAvg n I (fun y => ψ (J y)) x ^ 2 ≤ κ * ∑ x, ψ (J x) ^ 2 := by
  have hflux : ∀ m, L ≤ m → m < D → (1 - κ) * tailK J φ m ≤ cwK I J m * (φ (m + 1) - φ m) :=
    fun m _ _ => (flux_eq hIJ φ κ hκ m).le
  have hc := chen_bound hIJ L D hL hD φ hφ0 hmono (1 - κ) (by linarith) hflux ψ
  rw [hψ0, pythag I (fun y => ψ (J y))] at hc
  rcases (Nat.cast_nonneg (Fintype.card (DyckWordN n)) : (0 : ℝ) ≤ _).lt_or_eq with hM | hM
  · have : (1 - κ) * ∑ x, ψ (J x) ^ 2
        ≤ ∑ x, ψ (J x) ^ 2 - ∑ x, condAvg n I (fun y => ψ (J y)) x ^ 2 := by
      have h2 : (Fintype.card (DyckWordN n) : ℝ) * ((1 - κ) * ∑ x, ψ (J x) ^ 2)
          ≤ (Fintype.card (DyckWordN n) : ℝ) *
            (∑ x, ψ (J x) ^ 2 - ∑ x, condAvg n I (fun y => ψ (J y)) x ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left h2 hM
    linarith
  · have hE : IsEmpty (DyckWordN n) := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hM.symm)
    simp [Finset.univ_eq_empty]

end ACF
end DyckCert
