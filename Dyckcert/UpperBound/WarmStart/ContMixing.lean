/-
Paper §`sec:mixing`, eq. `(cont)`: `t^cont_mix(1/16) ≤ C n log(en)` from **arbitrary
point-mass starts** (indeed from arbitrary starts), with the paper's own pieces:

* entropy decay to `H(f_{T₁}) ≤ A log(en)` (`SectionTwelve.ent_le_after_time`),
* the literal warm start of eq. `(K)`–`(chi2)` (`WarmStart.warmStart_K_chi2`, `η = 1/32`),
* the `χ²` contraction at rate `λ_n ≥ 1/(3(2n−1))` (`WarmStart.chiSq_contraction_n3`,
  from the certified `gap_lower_n3`; no gap hypothesis remains),
* TV contraction and the triangle inequality.

Strict positivity of `f_t` from a point mass (irreducibility) is **not** used: the
point-mass start `δ` is replaced by the strictly positive `ρ = ¾ δ + ¼ π`, run to
`η + 1/64 = 3/64`; linearity of `S_t` and `π S_t = π` give
`‖δ S_T − π‖_TV = (4/3) ‖ρ S_T − π‖_TV ≤ 1/16` exactly.
The only hypothesis is the defective MLSI in the form of `contMixing_pos_of`
(discharged from Cryan–Guo–Mousa in `tContMix_sixteenth_of_CGM`).
-/
import Dyckcert.UpperBound.WarmStart.Contraction
namespace DyckCert
namespace WarmStart

open Finset
open SectionTwelve SectionTwelveAssembly

/-! ## The spectral finish for an arbitrary Poincaré constant -/

/-- From `χ²(ν‖π) ≤ B` and a Poincaré constant `c`, the chain started at `ν` is within
`ε` of `π` once `log B − log(4ε²) ≤ 2 (c/N_n) T`. -/
theorem tvR_le_of_chiSq (n : ℕ) (hn : 1 ≤ n) (c : ℝ)
    (hc : ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 → c * nrm2 n f ≤ dirich n f)
    (ν : DyckWordN n → ℝ) (hsum : ∑ x, ν x = 1) (B : ℝ) (hB : 0 < B)
    (hchi : chiSq n ν ≤ B) (ε : ℝ) (hε : 0 < ε) {T : ℝ} (hT : 0 ≤ T)
    (hTbig : Real.log B - Real.log (4 * ε ^ 2) ≤ 2 * (c / (numPairs n : ℝ)) * T) :
    tvR n (contDist n ν T) (piR n) ≤ ε := by
  have h1 : (2 * tvR n (contDist n ν T) (piR n)) ^ 2 ≤ chiSq n (contDist n ν T) :=
    tvR_sq_le_chiSq n ν T
  have h2 := chiSq_contraction_of_poincare n hn c hc ν hsum hT
  set a : ℝ := 2 * (c / (numPairs n : ℝ)) with hadef
  have h3 : Real.exp (-(a * T)) * chiSq n ν ≤ Real.exp (-(a * T)) * B :=
    mul_le_mul_of_nonneg_left hchi (Real.exp_pos _).le
  have h4 : Real.exp (-(a * T)) * B ≤ 4 * ε ^ 2 := by
    have e : Real.exp (-(a * T)) * B = Real.exp (Real.log B + -(a * T)) := by
      rw [Real.exp_add, Real.exp_log hB]; ring
    have e2 : 4 * ε ^ 2 = Real.exp (Real.log (4 * ε ^ 2)) :=
      (Real.exp_log (by positivity)).symm
    rw [e, e2]
    exact Real.exp_le_exp.mpr (by linarith)
  have htv0 := tvR_nonneg n (contDist n ν T) (piR n)
  nlinarith [h1, h2, h3, h4, htv0]

/-! ## Mixtures with `π` -/

/-- `ρ = a μ + (1−a) π` satisfies `‖ρ S_T − π‖_TV = |a| ‖μ S_T − π‖_TV`. -/
lemma tvR_mix_pi (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (μ : DyckWordN n → ℝ) (T : ℝ) :
    tvR n (contDist n (fun x => a * μ x + (1 - a) * piR n x) T) (piR n)
      = |a| * tvR n (contDist n μ T) (piR n) := by
  have hdiff : ∀ y, contDist n (fun x => a * μ x + (1 - a) * piR n x) T y - piR n y
      = a * (contDist n μ T y - piR n y) := by
    intro y
    rw [contDist_smul_add n a (1 - a) μ (piR n) T y, contDist_piR n hn T]
    ring
  unfold tvR
  rw [Finset.sum_congr rfl (fun y _ => by rw [hdiff y, abs_mul]), ← Finset.mul_sum]
  ring

/-! ## The paper's route from a strictly positive start -/

/-- **Entropy decay, literal warm start, spectral finish** (paper §`sec:mixing`), from a
strictly positive start, to any spectral target `ε ∈ (0, 1/2]`:
`‖μ S_T − π‖_TV ≤ η + ε` for all `T ≥ C n log(en)`.  The warm start is the paper's
`μ̃ = μ_{T₁}(· | Eᶜ)` with `K = exp(1 + H(f_{T₁})/η)`, and the spectral rate is
`λ_n ≥ 1/(3(2n−1))`; only the defective MLSI is assumed. -/
theorem contMixing_pos_paper (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hmlsi : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) →
      avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f)
    (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ μ : DyckWordN n → ℝ,
      (∀ x, 0 < μ x) → (∑ x, μ x) = 1 →
      ∀ T : ℝ, C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ T →
        tvR n (contDist n μ T) (piR n) ≤ eta + ε := by
  set A : ℝ := 32 * C₁ + 1 with hAdef
  set C₂ : ℝ := 32 * A + 2 with hC₂def
  have hC₂ : 0 < C₂ := by rw [hC₂def, hAdef]; linarith
  set D : ℝ := -Real.log (4 * ε ^ 2) with hDdef
  have hD : 0 ≤ D := by
    have h4 : 4 * ε ^ 2 ≤ 1 := by nlinarith
    have := Real.log_nonpos (by positivity) h4
    rw [hDdef]; linarith
  refine ⟨64 + 3 * (C₂ + D), by linarith, ?_⟩
  intro n hn μ hμ hsum T hT
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set L : ℝ := Real.log (Real.exp 1 * (n : ℝ)) with hLdef
  have hL1 : 1 ≤ L := one_le_log_en n hn
  -- Phase 1: entropy decay (paper eq. `(T1)`)
  obtain ⟨T₁, hT₁0, hT₁le, hT₁ent⟩ := ent_le_after_time n hn C₁ hC₁ (hmlsi n hn) μ hμ hsum
  set μ₁ : DyckWordN n → ℝ := contDist n μ T₁ with hμ₁def
  have hμ₁0 : ∀ x, 0 ≤ μ₁ x := fun x => contDist_nonneg n μ (fun y => (hμ y).le) hT₁0 x
  have hμ₁1 : ∑ x, μ₁ x = 1 := by rw [hμ₁def, contDist_mass n hn1 μ T₁, hsum]
  have hent : ent n (dens n μ₁) ≤ A * Real.log (Real.exp 1 * n) := hT₁ent
  -- Phase 2: the literal warm start of eq. `(K)`–`(chi2)`
  obtain ⟨hmassE, hc0, hc1, htvE, -, -, -, -, -⟩ := warmStart_K_chi2 n μ₁ hμ₁0 hμ₁1
  obtain ⟨-, -, hchi⟩ := warmStart_poly A n hn μ₁ hμ₁0 hμ₁1 hent
  set ν : DyckWordN n → ℝ := condOn n μ₁ (Eset n μ₁)ᶜ with hνdef
  -- Phase 3: the spectral finish at rate `λ_n ≥ 1/(3(2n−1))`
  have hN := numPairs_real n hn1
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  set T₂ : ℝ := 3 * (2 * (n : ℝ) - 1) * (C₂ * L + D) / 2 with hT₂def
  have hCLD : 0 ≤ C₂ * L + D := by nlinarith
  have hT₂0 : 0 ≤ T₂ := by rw [hT₂def]; positivity
  have hB : (0 : ℝ) < (Real.exp 1 * (n : ℝ)) ^ C₂ := Real.rpow_pos_of_pos (by positivity) _
  have hlogB : Real.log ((Real.exp 1 * (n : ℝ)) ^ C₂) = C₂ * L :=
    Real.log_rpow (by positivity) _
  have hrate : 2 * ((n : ℝ) / 3 / (numPairs n : ℝ)) * T₂ = C₂ * L + D := by
    rw [hN, hT₂def]
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp
  have hfin := tvR_le_of_chiSq n hn1 ((n : ℝ) / 3) (gap_lower_n3 n hn) ν hc1 _ hB hchi ε hε
    hT₂0 (by rw [hlogB, hrate]; linarith [hDdef])
  -- Combine: TV contraction and the triangle inequality
  have hcomb : tvR n (contDist n μ (T₁ + T₂)) (piR n) ≤ eta + ε := by
    have h1 : contDist n μ (T₁ + T₂) = contDist n μ₁ T₂ := (contDist_add n μ T₁ T₂).symm
    have h2 := tvR_triangle n (contDist n μ₁ T₂) (contDist n ν T₂) (piR n)
    have h3 := tvR_contDist_le n hn1 μ₁ ν hT₂0
    rw [h1]
    linarith [htvE, hmassE]
  -- Extend to every later time
  have hT₂le : T₂ ≤ 3 * (C₂ + D) * (n : ℝ) * L := by
    rw [hT₂def]
    have hDL : D ≤ D * L := le_mul_of_one_le_right hD hL1
    nlinarith
  have hle : T₁ + T₂ ≤ T := by nlinarith [hT₁le, hT₂le, hT]
  have hmono := tvR_contDist_pi_le n hn1 μ (s := T₁ + T₂) (t := T - (T₁ + T₂))
    (by linarith)
  rw [show T₁ + T₂ + (T - (T₁ + T₂)) = T by ring] at hmono
  linarith

/-! ## eq. `(cont)`: arbitrary starts, in particular arbitrary point masses -/

/-- **`‖μ S_T − π‖_TV ≤ 1/16` from an arbitrary start** for `T ≥ C n log(en)`, under the
defective MLSI only.  Apply `contMixing_pos_paper` (target `η + 1/64 = 3/64`) to the
strictly positive `ρ = ¾ μ + ¼ π`, and use `‖ρ S_T − π‖ = ¾ ‖μ S_T − π‖`. -/
theorem contMixing_prob_sixteenth (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hmlsi : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) →
      avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ μ : DyckWordN n → ℝ,
      (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
      ∀ T : ℝ, C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ T →
        tvR n (contDist n μ T) (piR n) ≤ 1 / 16 := by
  obtain ⟨C, hC, hmix⟩ := contMixing_pos_paper C₁ hC₁ hmlsi (1 / 64) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro n hn μ hμ0 hμ1 T hT
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hρpos : ∀ x, 0 < (3 / 4 : ℝ) * μ x + (1 - 3 / 4) * piR n x := by
    intro x
    have := piR_pos n x
    have := hμ0 x
    nlinarith
  have hρsum : ∑ x, ((3 / 4 : ℝ) * μ x + (1 - 3 / 4) * piR n x) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ1, piR_sum]
    norm_num
  have h := hmix n hn _ hρpos hρsum T hT
  rw [tvR_mix_pi n hn1, eta_eq] at h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at h
  linarith

/-- **Paper eq. `(cont)` from arbitrary point masses**: under the defective MLSI,
`‖δ_{x₀} S_T − π‖_TV ≤ 1/16` for every `x₀` and every `T ≥ C n log(en)`. -/
theorem contMixing_delta_sixteenth (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hmlsi : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) →
      avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x₀ : DyckWordN n,
      ∀ T : ℝ, C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ T →
        tvR n (contDist n (deltaR n x₀) T) (piR n) ≤ 1 / 16 := by
  obtain ⟨C, hC, hmix⟩ := contMixing_prob_sixteenth C₁ hC₁ hmlsi
  exact ⟨C, hC, fun n hn x₀ T hT =>
    hmix n hn (deltaR n x₀) (deltaR_nonneg n x₀) (deltaR_sum n x₀) T hT⟩

/-- The continuous-time mixing time
`t^cont_mix(ε) = inf {t ≥ 0 : max_{x₀} ‖δ_{x₀} S_t − π‖_TV ≤ ε}`. -/
noncomputable def tContMix (n : ℕ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ x₀ : DyckWordN n, tvR n (contDist n (deltaR n x₀) t) (piR n) ≤ ε}

/-- **Paper eq. `(cont)`, boxed**: `t^cont_mix(1/16) ≤ C n log(en)`, under the
defective MLSI (`prop:mlsi`) only. -/
theorem tContMix_sixteenth_le (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hmlsi : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) →
      avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      tContMix n (1 / 16) ≤ C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
  obtain ⟨C, hC, hmix⟩ := contMixing_delta_sixteenth C₁ hC₁ hmlsi
  refine ⟨C, hC, fun n hn => ?_⟩
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hL : 0 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by linarith [one_le_log_en n hn]
  refine csInf_le ⟨0, fun t ht => ht.1⟩ ⟨by positivity, fun x₀ => hmix n hn x₀ _ le_rfl⟩

/-- **Paper eq. `(cont)` assuming only Cryan–Guo–Mousa**, as in `mixing_upper_main`:
the defective MLSI is discharged by `UpperAssembly.defective_MLSI_of`. -/
theorem tContMix_sixteenth_of_CGM (hCGM : OneSided.CGMContraction) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      tContMix n (1 / 16) ≤ C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ∧
      ∀ x₀ : DyckWordN n, ∀ T : ℝ, C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ T →
        tvR n (contDist n (deltaR n x₀) T) (piR n) ≤ 1 / 16 := by
  obtain ⟨C₁, hC₁, hmlsi⟩ :=
    UpperAssembly.defective_MLSI_of (OneSided.cgmFactorization_of_abstract hCGM)
  obtain ⟨C, hC, hmix⟩ := contMixing_delta_sixteenth C₁ hC₁ hmlsi
  refine ⟨C, hC, fun n hn => ⟨?_, hmix n hn⟩⟩
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hL : 0 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by linarith [one_le_log_en n hn]
  exact csInf_le ⟨0, fun t ht => ht.1⟩ ⟨by positivity, fun x₀ => hmix n hn x₀ _ le_rfl⟩

end WarmStart
end DyckCert
