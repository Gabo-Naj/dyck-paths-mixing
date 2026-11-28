/-
Paper §`sec:mixing`, "From logarithmic entropy to a polynomial warm start":
equations `(K)` and `(chi2)` with the paper's **literal** construction.

* `eta = 1/32`, `f = dμ/dπ` (`dens n μ`),
* `K := exp(1 + H(f)/η)` (`Klevel`), built from the **actual** entropy `H(f)`,
* `E := {x : f(x) > K}` (`Eset`),
* `μ̃ := μ(· | Eᶜ)` (`condOn n μ (Eset n μ)ᶜ`), `g = dμ̃/dπ`,
* `χ²(ν ‖ π) := E_π[(dν/dπ − 1)²]` (`chiSq`), shown equal to `E_π g² − 1`,
* `‖g‖_∞ := max_x |g x|` (`supNorm`).

Main results: `mass_Eset_le` (`μ(E) ≤ η`), `supNorm_dens_cond_le` (`‖g‖_∞ ≤ K/(1−η)`),
`chiSq_le_supNorm` (`χ²(μ̃‖π) ≤ ‖g‖_∞ − 1`), `warmStart_poly` (`K ≤ (en)^C` and
`‖g‖_∞ − 1 ≤ (en)^C` when `H(f) ≤ A log(en)`), bundled in `warmStart_K_chi2`.
-/
import Dyckcert.UpperBound.SectionTwelveAssembly
namespace DyckCert
namespace WarmStart

open Finset
open SectionTwelve SectionTwelveAssembly

/-! ## Definitions (paper eq. `(K)`) -/

/-- The truncation parameter `η = 1/32`. -/
noncomputable def eta : ℝ := 1 / 32

lemma eta_eq : eta = 1 / 32 := rfl

/-- The density `dμ/dπ = μ · |D_n|` of a real law with respect to the uniform law. -/
noncomputable def dens (n : ℕ) (μ : DyckWordN n → ℝ) : DyckWordN n → ℝ :=
  fun x => μ x * (Fintype.card (DyckWordN n) : ℝ)

/-- eq. `(K)`: `K := exp(1 + H(f)/η)`, `f = dμ/dπ`, with the actual entropy `H(f)`. -/
noncomputable def Klevel (n : ℕ) (μ : DyckWordN n → ℝ) : ℝ :=
  Real.exp (1 + ent n (dens n μ) / eta)

/-- eq. `(K)`: `E := {x : f(x) > K}`. -/
noncomputable def Eset (n : ℕ) (μ : DyckWordN n → ℝ) : Finset (DyckWordN n) :=
  univ.filter (fun x => Klevel n μ < dens n μ x)

/-- `μ(S) = ∑_{x ∈ S} μ(x)`. -/
noncomputable def mass (n : ℕ) (μ : DyckWordN n → ℝ) (S : Finset (DyckWordN n)) : ℝ :=
  ∑ x ∈ S, μ x

/-- The conditional law `μ(· | S)`, i.e. `x ↦ μ(x) 1_S(x) / μ(S)`. -/
noncomputable def condOn (n : ℕ) (μ : DyckWordN n → ℝ) (S : Finset (DyckWordN n)) :
    DyckWordN n → ℝ :=
  fun x => (if x ∈ S then μ x else 0) / mass n μ S

/-- `‖g‖_∞ = max_x |g(x)|`. -/
noncomputable def supNorm (n : ℕ) (g : DyckWordN n → ℝ) : ℝ := ⨆ x, |g x|

/-- `χ²(ν ‖ π) = E_π[(dν/dπ − 1)²] = ∑_x (ν(x) − π(x))²/π(x)`. -/
noncomputable def chiSq (n : ℕ) (ν : DyckWordN n → ℝ) : ℝ :=
  (∑ x, (dens n ν x - 1) ^ 2) / (Fintype.card (DyckWordN n) : ℝ)

/-! ## Elementary facts -/

lemma nonempty_word (n : ℕ) : Nonempty (DyckWordN n) :=
  ⟨⟨fun i : Fin (2 * n) => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩

lemma le_supNorm (n : ℕ) (g : DyckWordN n → ℝ) (x : DyckWordN n) : |g x| ≤ supNorm n g :=
  le_ciSup (f := fun y => |g y|) (Finite.bddAbove_range _) x

lemma supNorm_le (n : ℕ) (g : DyckWordN n → ℝ) {B : ℝ} (h : ∀ x, |g x| ≤ B) :
    supNorm n g ≤ B := by
  haveI := nonempty_word n
  exact ciSup_le h

lemma sum_dens (n : ℕ) (μ : DyckWordN n → ℝ) (hμ1 : ∑ x, μ x = 1) :
    ∑ x, dens n μ x = (Fintype.card (DyckWordN n) : ℝ) := by
  unfold dens
  rw [← Finset.sum_mul, hμ1, one_mul]

/-- For a probability vector, `χ²(ν‖π) = E_π[g²] − 1` with `g = dν/dπ`. -/
lemma chiSq_eq (n : ℕ) (ν : DyckWordN n → ℝ) (hν1 : ∑ x, ν x = 1) :
    chiSq n ν = (∑ x, dens n ν x ^ 2) / (Fintype.card (DyckWordN n) : ℝ) - 1 := by
  have hM := card_pos_real n
  have e : ∀ x, (dens n ν x - 1) ^ 2 = dens n ν x ^ 2 - 2 * dens n ν x + 1 :=
    fun x => by ring
  unfold chiSq
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_dens n ν hν1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  field_simp
  ring

/-- For a probability vector, `H(f) = E_π φ(f)` with `φ(u) = u log u − u + 1`. -/
lemma ent_dens_eq (n : ℕ) (μ : DyckWordN n → ℝ) (hμ1 : ∑ x, μ x = 1) :
    ent n (dens n μ) * (Fintype.card (DyckWordN n) : ℝ)
      = ∑ x, (dens n μ x * Real.log (dens n μ x) - dens n μ x + 1) := by
  have hM := card_pos_real n
  have havg : avgOn n univ (dens n μ) = 1 := by
    rw [avgOn, Finset.card_univ, sum_dens n μ hμ1, div_self hM.ne']
  have hsum : ∑ x, (dens n μ x * Real.log (dens n μ x) - dens n μ x + 1)
      = ∑ x, dens n μ x * Real.log (dens n μ x) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_dens n μ hμ1, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [hsum]
  unfold ent entOn
  rw [havg, Real.log_one, mul_zero, sub_zero, avgOn, Finset.card_univ]
  field_simp

lemma ent_dens_nonneg (n : ℕ) (μ : DyckWordN n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) : 0 ≤ ent n (dens n μ) := by
  have hM := card_pos_real n
  have h := ent_dens_eq n μ hμ1
  have h0 : 0 ≤ ∑ x, (dens n μ x * Real.log (dens n μ x) - dens n μ x + 1) :=
    Finset.sum_nonneg fun x _ => phi_nonneg _ (mul_nonneg (hμ0 x) hM.le)
  rw [← h] at h0
  exact nonneg_of_mul_nonneg_left h0 hM

/-! ## `μ(E) ≤ η` (paper, after eq. `(K)`) -/

/-- On `E`, `φ(f) ≥ f (log K − 1) + 1 = f · H(f)/η + 1`. -/
lemma phi_ge_on_E (n : ℕ) (μ : DyckWordN n → ℝ) (x : DyckWordN n) (hx : x ∈ Eset n μ) :
    dens n μ x * (ent n (dens n μ) / eta) + 1
      ≤ dens n μ x * Real.log (dens n μ x) - dens n μ x + 1 := by
  have hxK : Klevel n μ < dens n μ x := (Finset.mem_filter.mp hx).2
  have hK : 0 < Klevel n μ := Real.exp_pos _
  have hfx : 0 < dens n μ x := lt_trans hK hxK
  have hlogK : Real.log (Klevel n μ) = 1 + ent n (dens n μ) / eta := by
    rw [Klevel, Real.log_exp]
  have hlog : 1 + ent n (dens n μ) / eta ≤ Real.log (dens n μ x) := by
    rw [← hlogK]; exact Real.log_le_log hK hxK.le
  have h2 := mul_le_mul_of_nonneg_left hlog hfx.le
  nlinarith [h2]

/-- **`μ(E) ≤ η`** (paper: "whence `μ(E) = E_π[f 1_E] ≤ η`"), with `K` built from the
actual entropy `H(f)`; the case `H(f) = 0` (where `E = ∅`) is included. -/
theorem mass_Eset_le (n : ℕ) (μ : DyckWordN n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) : mass n μ (Eset n μ) ≤ eta := by
  classical
  have hM := card_pos_real n
  set M : ℝ := (Fintype.card (DyckWordN n) : ℝ) with hMdef
  set H : ℝ := ent n (dens n μ) with hHdef
  have hH0 : 0 ≤ H := ent_dens_nonneg n μ hμ0 hμ1
  have hphi : ∀ x, 0 ≤ dens n μ x * Real.log (dens n μ x) - dens n μ x + 1 :=
    fun x => phi_nonneg _ (mul_nonneg (hμ0 x) hM.le)
  -- `∑_E φ(f) ≤ ∑ φ(f) = M H`
  have h1 : ∑ x ∈ Eset n μ, (dens n μ x * Real.log (dens n μ x) - dens n μ x + 1) ≤ H * M := by
    rw [hHdef, ent_dens_eq n μ hμ1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hphi x)
  -- `∑_E φ(f) ≥ (H/η) ∑_E f + ∑_E 1`
  have h2 : ∑ x ∈ Eset n μ, (dens n μ x * (H / eta) + 1)
      ≤ ∑ x ∈ Eset n μ, (dens n μ x * Real.log (dens n μ x) - dens n μ x + 1) :=
    Finset.sum_le_sum fun x hx => phi_ge_on_E n μ x hx
  have h3 : ∑ x ∈ Eset n μ, (dens n μ x * (H / eta) + 1)
      = (H / eta) * M * mass n μ (Eset n μ) + ((Eset n μ).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mass, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold dens; ring
  -- `μ(E) ≤ |E|`, as `μ ≤ 1` pointwise
  have hμle : ∀ x, μ x ≤ 1 := fun x => by
    rw [← hμ1]
    exact Finset.single_le_sum (fun y _ => hμ0 y) (Finset.mem_univ x)
  have h4 : mass n μ (Eset n μ) ≤ ((Eset n μ).card : ℝ) := by
    rw [mass]
    calc ∑ x ∈ Eset n μ, μ x ≤ ∑ _x ∈ Eset n μ, (1 : ℝ) := Finset.sum_le_sum fun x _ => hμle x
      _ = ((Eset n μ).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  by_contra hcon
  have hcon : eta < mass n μ (Eset n μ) := lt_of_not_ge hcon
  have heta : (0 : ℝ) < eta := by rw [eta_eq]; norm_num
  have h5 : H * M ≤ (H / eta) * M * mass n μ (Eset n μ) := by
    have hq : 1 ≤ mass n μ (Eset n μ) / eta := by rw [le_div_iff₀ heta]; linarith
    have e : (H / eta) * M * mass n μ (Eset n μ) = (H * M) * (mass n μ (Eset n μ) / eta) := by
      field_simp
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg hH0 hM.le) hq
  linarith [h1, h2, h3, h4, h5]

/-! ## The conditioned law `μ̃ = μ(· | Eᶜ)` -/

lemma mass_compl (n : ℕ) (μ : DyckWordN n → ℝ) (hμ1 : ∑ x, μ x = 1)
    (E : Finset (DyckWordN n)) : mass n μ Eᶜ = 1 - mass n μ E := by
  have h := Finset.sum_compl_add_sum E μ
  rw [hμ1] at h
  unfold mass
  linarith

lemma condOn_nonneg (n : ℕ) (μ : DyckWordN n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (S : Finset (DyckWordN n)) (hS : 0 < mass n μ S) (x : DyckWordN n) :
    0 ≤ condOn n μ S x := by
  unfold condOn
  refine div_nonneg ?_ hS.le
  split
  · exact hμ0 x
  · exact le_rfl

lemma condOn_sum (n : ℕ) (μ : DyckWordN n → ℝ) (S : Finset (DyckWordN n))
    (hS : 0 < mass n μ S) : ∑ x, condOn n μ S x = 1 := by
  classical
  unfold condOn
  rw [← Finset.sum_div, Finset.sum_ite_mem, Finset.univ_inter]
  exact div_self hS.ne'

/-- The density of the conditioned law: `g = dμ̃/dπ = f 1_S / μ(S)`. -/
lemma dens_condOn (n : ℕ) (μ : DyckWordN n → ℝ) (S : Finset (DyckWordN n))
    (x : DyckWordN n) :
    dens n (condOn n μ S) x = dens n μ x * (if x ∈ S then 1 else 0) / mass n μ S := by
  unfold dens condOn
  split <;> ring

/-- "Conditioning removes exactly the mass of `E`": `‖μ − μ(·|Eᶜ)‖_TV = μ(E)`. -/
theorem tvR_condOn_compl (n : ℕ) (μ : DyckWordN n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (E : Finset (DyckWordN n)) (hE : 0 < mass n μ Eᶜ) :
    tvR n μ (condOn n μ Eᶜ) = mass n μ E := by
  classical
  set m : ℝ := mass n μ Eᶜ with hmdef
  have hmc := mass_compl n μ hμ1 E
  have hp0 : 0 ≤ mass n μ E := Finset.sum_nonneg fun x _ => hμ0 x
  have hin : ∀ x ∈ E, |μ x - condOn n μ Eᶜ x| = μ x := by
    intro x hx
    have hx' : x ∉ Eᶜ := by simpa using hx
    unfold condOn
    rw [if_neg hx', zero_div, sub_zero, abs_of_nonneg (hμ0 x)]
  have hout : ∀ x ∈ Eᶜ, |μ x - condOn n μ Eᶜ x| = μ x * (mass n μ E / m) := by
    intro x hx
    unfold condOn
    rw [if_pos hx]
    have e : μ x - μ x / m = -(μ x * (mass n μ E / m)) := by
      rw [← hmdef] at hmc
      field_simp
      rw [hmc]; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (hμ0 x) (div_nonneg hp0 hE.le))]
  unfold tvR
  rw [← Finset.sum_compl_add_sum E, Finset.sum_congr rfl hout, Finset.sum_congr rfl hin,
    ← Finset.sum_mul]
  have e2 : (∑ x ∈ Eᶜ, μ x) * (mass n μ E / m) = mass n μ E := by
    have : (∑ x ∈ Eᶜ, μ x) = m := rfl
    rw [this]; field_simp
  rw [e2]
  unfold mass
  ring

/-- `μ(Eᶜ) ≥ 1 − η`. -/
lemma mass_compl_Eset_ge (n : ℕ) (μ : DyckWordN n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) : 1 - eta ≤ mass n μ (Eset n μ)ᶜ := by
  rw [mass_compl n μ hμ1]
  linarith [mass_Eset_le n μ hμ0 hμ1]

lemma one_sub_eta_pos : (0 : ℝ) < 1 - eta := by rw [eta_eq]; norm_num

/-- **`‖g‖_∞ ≤ K/(1−η)`** for `g = dμ̃/dπ`, `μ̃ = μ(· | Eᶜ)`. -/
theorem supNorm_dens_cond_le (n : ℕ) (μ : DyckWordN n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) :
    supNorm n (dens n (condOn n μ (Eset n μ)ᶜ)) ≤ Klevel n μ / (1 - eta) := by
  classical
  have hM := card_pos_real n
  have hm := mass_compl_Eset_ge n μ hμ0 hμ1
  have he := one_sub_eta_pos
  have hmpos : 0 < mass n μ (Eset n μ)ᶜ := lt_of_lt_of_le he hm
  have hK : 0 < Klevel n μ := Real.exp_pos _
  refine supNorm_le n _ fun x => ?_
  rw [dens_condOn]
  by_cases hx : x ∈ (Eset n μ)ᶜ
  · rw [if_pos hx, mul_one]
    have hxE : x ∉ Eset n μ := by simpa using hx
    have hfK : dens n μ x ≤ Klevel n μ := by
      by_contra h
      exact hxE (Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_not_ge h⟩)
    have hf0 : 0 ≤ dens n μ x := mul_nonneg (hμ0 x) hM.le
    rw [abs_of_nonneg (div_nonneg hf0 hmpos.le)]
    calc dens n μ x / mass n μ (Eset n μ)ᶜ ≤ Klevel n μ / mass n μ (Eset n μ)ᶜ :=
          div_le_div_of_nonneg_right hfK hmpos.le
      _ ≤ Klevel n μ / (1 - eta) := div_le_div_of_nonneg_left hK.le he hm
  · rw [if_neg hx, mul_zero, zero_div, abs_zero]
    exact (div_pos hK he).le

/-- **`χ²(ν‖π) ≤ ‖g‖_∞ − 1`** for any probability vector `ν`, `g = dν/dπ`
(since `E_π g² ≤ ‖g‖_∞ E_π g = ‖g‖_∞`). -/
theorem chiSq_le_supNorm (n : ℕ) (ν : DyckWordN n → ℝ) (hν0 : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) : chiSq n ν ≤ supNorm n (dens n ν) - 1 := by
  have hM := card_pos_real n
  have hMn : 0 < Fintype.card (DyckWordN n) := by exact_mod_cast hM
  have hg0 : ∀ x, 0 ≤ dens n ν x := fun x => mul_nonneg (hν0 x) hM.le
  have hgB : ∀ x, dens n ν x ≤ supNorm n (dens n ν) := fun x =>
    (le_abs_self _).trans (le_supNorm n _ x)
  have h := second_moment_le n (dens n ν) _ hg0 hgB (sum_dens n ν hν1) hMn
  rw [← Finset.sum_div] at h
  rw [chiSq_eq n ν hν1]
  linarith

/-! ## The polynomial bounds `K ≤ (en)^C` and `(chi2)` -/

/-- `K/(1−η) ≤ (en)^{32A+2}` whenever `H(f) ≤ A log(en)` (any real `A`). -/
lemma K_div_le_pow (A : ℝ) (n : ℕ) (hn : 2 ≤ n) (μ : DyckWordN n → ℝ)
    (hent : ent n (dens n μ) ≤ A * Real.log (Real.exp 1 * n)) :
    Klevel n μ / (1 - eta) ≤ (Real.exp 1 * (n : ℝ)) ^ (32 * A + 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hen : (0 : ℝ) < Real.exp 1 * (n : ℝ) := mul_pos (Real.exp_pos 1) hnR
  set L : ℝ := Real.log (Real.exp 1 * (n : ℝ)) with hLdef
  have hL1 : 1 ≤ L := one_le_log_en n hn
  have hKdiv : Klevel n μ / (1 - eta)
      = Real.exp (Real.log (32 / 31) + (1 + ent n (dens n μ) * 32)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 32 / 31), Klevel, eta_eq]
    have e : ent n (dens n μ) / (1 / 32) = ent n (dens n μ) * 32 := by field_simp
    rw [e]
    field_simp
    ring
  have hlog3231 : Real.log (32 / 31) ≤ 1 / 31 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 32 / 31 by norm_num)
    linarith
  rw [hKdiv, Real.rpow_def_of_pos hen, ← hLdef]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [hent, hL1, hlog3231]

/-- **Paper eq. `(K)` and `(chi2)`**, polynomial part: if `H(f) ≤ A log(en)` then
`K ≤ (en)^C`, `‖g‖_∞ − 1 ≤ (en)^C` and `χ²(μ̃‖π) ≤ (en)^C`, with `C = 32A + 2`. -/
theorem warmStart_poly (A : ℝ) (n : ℕ) (hn : 2 ≤ n) (μ : DyckWordN n → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hent : ent n (dens n μ) ≤ A * Real.log (Real.exp 1 * n)) :
    Klevel n μ ≤ (Real.exp 1 * (n : ℝ)) ^ (32 * A + 2) ∧
      supNorm n (dens n (condOn n μ (Eset n μ)ᶜ)) - 1
        ≤ (Real.exp 1 * (n : ℝ)) ^ (32 * A + 2) ∧
      chiSq n (condOn n μ (Eset n μ)ᶜ) ≤ (Real.exp 1 * (n : ℝ)) ^ (32 * A + 2) := by
  have hKd := K_div_le_pow A n hn μ hent
  have hK : 0 < Klevel n μ := Real.exp_pos _
  have he := one_sub_eta_pos
  have hKle : Klevel n μ ≤ Klevel n μ / (1 - eta) := by
    rw [le_div_iff₀ he, eta_eq]
    nlinarith
  have hsup := supNorm_dens_cond_le n μ hμ0 hμ1
  have hmpos : 0 < mass n μ (Eset n μ)ᶜ :=
    lt_of_lt_of_le he (mass_compl_Eset_ge n μ hμ0 hμ1)
  have hchi := chiSq_le_supNorm n (condOn n μ (Eset n μ)ᶜ)
    (condOn_nonneg n μ hμ0 _ hmpos) (condOn_sum n μ _ hmpos)
  refine ⟨hKle.trans hKd, by linarith, by linarith⟩

/-- **Paper §`sec:mixing`, eq. `(K)`–`(chi2)`, bundled.**  For any real probability
vector `μ` on `D_n`, with `η = 1/32`, `f = dμ/dπ`, `K = exp(1 + H(f)/η)`, `E = {f > K}`,
`μ̃ = μ(· | Eᶜ)` and `g = dμ̃/dπ`:
`μ(E) ≤ η`; `μ̃` is a probability vector with `‖μ − μ̃‖_TV = μ(E)`;
`g = f 1_{Eᶜ}/μ(Eᶜ)`; `‖g‖_∞ ≤ K/(1−η)`; `χ²(μ̃‖π) = E_π g² − 1 ≤ ‖g‖_∞ − 1`;
and, if `H(f) ≤ A log(en)` and `n ≥ 2`, `K ≤ (en)^C` and `‖g‖_∞ − 1 ≤ (en)^C`
with `C = 32A + 2`. -/
theorem warmStart_K_chi2 (n : ℕ) (μ : DyckWordN n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) :
    mass n μ (Eset n μ) ≤ eta ∧
      (∀ x, 0 ≤ condOn n μ (Eset n μ)ᶜ x) ∧ (∑ x, condOn n μ (Eset n μ)ᶜ x = 1) ∧
      tvR n μ (condOn n μ (Eset n μ)ᶜ) = mass n μ (Eset n μ) ∧
      (∀ x, dens n (condOn n μ (Eset n μ)ᶜ) x
        = dens n μ x * (if x ∈ (Eset n μ)ᶜ then 1 else 0) / mass n μ (Eset n μ)ᶜ) ∧
      supNorm n (dens n (condOn n μ (Eset n μ)ᶜ)) ≤ Klevel n μ / (1 - eta) ∧
      chiSq n (condOn n μ (Eset n μ)ᶜ)
        = (∑ x, dens n (condOn n μ (Eset n μ)ᶜ) x ^ 2) / (Fintype.card (DyckWordN n) : ℝ)
          - 1 ∧
      chiSq n (condOn n μ (Eset n μ)ᶜ) ≤ supNorm n (dens n (condOn n μ (Eset n μ)ᶜ)) - 1 ∧
      ∀ A : ℝ, 2 ≤ n → ent n (dens n μ) ≤ A * Real.log (Real.exp 1 * n) →
        Klevel n μ ≤ (Real.exp 1 * (n : ℝ)) ^ (32 * A + 2) ∧
        supNorm n (dens n (condOn n μ (Eset n μ)ᶜ)) - 1
          ≤ (Real.exp 1 * (n : ℝ)) ^ (32 * A + 2) := by
  have he := one_sub_eta_pos
  have hmpos : 0 < mass n μ (Eset n μ)ᶜ :=
    lt_of_lt_of_le he (mass_compl_Eset_ge n μ hμ0 hμ1)
  have hc0 := condOn_nonneg n μ hμ0 _ hmpos
  have hc1 := condOn_sum n μ _ hmpos
  refine ⟨mass_Eset_le n μ hμ0 hμ1, hc0, hc1, tvR_condOn_compl n μ hμ0 hμ1 _ hmpos,
    fun x => dens_condOn n μ _ x, supNorm_dens_cond_le n μ hμ0 hμ1, chiSq_eq n _ hc1,
    chiSq_le_supNorm n _ hc0 hc1, fun A hn hent => ?_⟩
  obtain ⟨h1, h2, -⟩ := warmStart_poly A n hn μ hμ0 hμ1 hent
  exact ⟨h1, h2⟩

end WarmStart
end DyckCert
