/-
Paper §`sec:mixing`, eq. `T1`:

  "While `H(f_t) ≥ A log(en)`, Proposition `prop:mlsi` and (dissipation) give
  `−(d/dt) H(f_t) ≥ (c''/n) H(f_t)`, so the entropy decays exponentially with
  rate `c''/n`.  Starting from level `n log 4` and stopping at level
  `A log(en)`, the first time `T₁` with `H(f_{T₁}) ≤ A log(en)` satisfies
  `T₁ ≤ C n log(en)`."

Proved directly from a point mass (indeed from ANY initial probability law),
with the defective MLSI taken as a hypothesis in exactly the form used by
`SectionTwelve.ent_le_after_time`.  Constants: `A = 32 C₁ + 1`, `C = 64`.
-/
import Dyckcert.UpperBound.PointMass.InitialEntropy
namespace DyckCert
namespace PointMass

open Finset SectionTwelve SectionTwelveAssembly

/-- Grönwall estimate needing the derivative only on `(0, ∞)`, plus continuity
on `[0, ∞)`: if `H' ≤ −a(H − K)` for `s > 0`, then
`H t − K ≤ e^{−at}(H 0 − K)` for `t ≥ 0`. -/
lemma exp_decay_of_deriv_le_pos {H D : ℝ → ℝ} {a K : ℝ}
    (hc : ContinuousOn H (Set.Ici 0))
    (hH : ∀ s : ℝ, 0 < s → HasDerivAt H (D s) s)
    (hle : ∀ s : ℝ, 0 < s → D s ≤ -a * (H s - K))
    {t : ℝ} (ht : 0 ≤ t) :
    H t - K ≤ Real.exp (-(a * t)) * (H 0 - K) := by
  set g : ℝ → ℝ := fun s => Real.exp (a * s) * (H s - K) with hgdef
  have hgd : ∀ s : ℝ, 0 < s →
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
  have hgc : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.mul ?_ (hc.sub continuousOn_const)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hanti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hgc ?_ ?_
    · rw [interior_Ici]
      intro s hs
      exact ((hgd s (Set.mem_Ioi.mp hs)).differentiableAt).differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hs0 : (0 : ℝ) < s := Set.mem_Ioi.mp hs
      rw [(hgd s hs0).deriv]
      have hkey : a * (H s - K) + D s ≤ 0 := by linarith [hle s hs0]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hkey
  have hgt : g t ≤ g 0 :=
    hanti (Set.self_mem_Ici) (Set.mem_Ici.mpr ht) ht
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

/-- **Exponential entropy decay from ANY initial probability law** (in
particular a point mass), under the defective MLSI at `n`: the hypothesis
`hmlsi` is exactly the one of `SectionTwelve.ent_contDens_decay`, which needed
a strictly positive initial law. -/
theorem ent_contDens_decay_of_prob (n : ℕ) (hn : 1 ≤ n) (C₁ : ℝ)
    (hmlsi : ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f)
    (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ent n (contDens n μ t)
      ≤ 32 * C₁ * Real.log (Real.exp 1 * n)
        + Real.exp (-(1 / (32 * (2 * (n : ℝ) - 1)) * t))
          * (ent n (contDens n μ 0) - 32 * C₁ * Real.log (Real.exp 1 * n)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hN := numPairs_real n hn
  have hNpos : (0 : ℝ) < ((numPairs n : ℕ) : ℝ) := by rw [hN]; positivity
  set L : ℝ := Real.log (Real.exp 1 * (n : ℝ)) with hLdef
  have hderiv : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun u : ℝ => ent n (contDens n μ u))
        ((fun u : ℝ => -(diss n (contDens n μ u)) / ((numPairs n : ℕ) : ℝ)) s) s := by
    intro s hs
    exact hasDerivAt_ent_contDens_of_prob n hn μ hμ hsum hs
  have hbound : ∀ s : ℝ, 0 < s →
      (fun u : ℝ => -(diss n (contDens n μ u)) / ((numPairs n : ℕ) : ℝ)) s
        ≤ -(1 / (32 * (2 * (n : ℝ) - 1)))
          * ((fun u : ℝ => ent n (contDens n μ u)) s - 32 * C₁ * L) := by
    intro s hs
    have hmls := hmlsi (contDens n μ s) (fun x => contDens_pos_of_prob n μ hμ hsum hs x)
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
  have h := exp_decay_of_deriv_le_pos (H := fun u : ℝ => ent n (contDens n μ u))
    (D := fun u : ℝ => -(diss n (contDens n μ u)) / ((numPairs n : ℕ) : ℝ))
    (a := 1 / (32 * (2 * (n : ℝ) - 1))) (K := 32 * C₁ * L)
    (continuous_ent_contDens n hn μ hsum).continuousOn hderiv hbound ht
  linarith [h]

/-- `log(en) ≥ 1` for `n ≥ 1`. -/
lemma one_le_log_en_of_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Real.log (Real.exp 1 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt (by linarith)), Real.log_exp]
  linarith [Real.log_nonneg hn']

/-- The defective MLSI forces `C₁ ≥ 0` (test it on `f ≡ 1`); so no separate
sign hypothesis on `C₁` is needed. -/
lemma C₁_nonneg_of_mlsi (n : ℕ) (hn : 1 ≤ n) (C₁ : ℝ)
    (hmlsi : ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f) :
    0 ≤ C₁ := by
  have hcard : (Fintype.card (DyckWordN n) : ℝ) ≠ 0 := (card_pos_real n).ne'
  have havg : avgOn n univ (fun _ => (1 : ℝ)) = 1 := by
    unfold avgOn
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact div_self hcard
  have h := hmlsi (fun _ => 1) (fun _ => one_pos) havg
  have he : ent n (fun _ => (1 : ℝ)) = 0 := by
    unfold ent entOn
    rw [havg]
    simp [avgOn]
  have hd : diss n (fun _ => (1 : ℝ)) = 0 := by
    unfold diss psi
    simp
  rw [he, hd] at h
  have hL := one_le_log_en_of_pos n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra hneg
  have hneg' : C₁ < 0 := lt_of_not_ge hneg
  have : 0 < -C₁ * n * Real.log (Real.exp 1 * n) := by
    have h1 : 0 < -C₁ := by linarith
    have h2 : (0 : ℝ) < n * Real.log (Real.exp 1 * n) := by positivity
    nlinarith
  linarith

/-- **The first hitting time** `T₁ = inf{t ≥ 0 : H(f_t) ≤ L}` of entropy level
`L`, for the evolution `f_t = (μ S_t)/π` started from `μ`. -/
noncomputable def firstHit (n : ℕ) (μ : DyckWordN n → ℝ) (L : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ent n (contDens n μ t) ≤ L}

/-- Basic properties of the first hitting time, once the level is reached at
all: it is attained (by continuity of `t ↦ H(f_t)`), the entropy is strictly
above `L` before it, and it is below every hitting time. -/
theorem firstHit_spec (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ) (hsum : ∑ x, μ x = 1)
    (L : ℝ) (hne : ∃ t, 0 ≤ t ∧ ent n (contDens n μ t) ≤ L) :
    0 ≤ firstHit n μ L ∧ ent n (contDens n μ (firstHit n μ L)) ≤ L ∧
      (∀ t, 0 ≤ t → t < firstHit n μ L → L < ent n (contDens n μ t)) ∧
      (∀ t, 0 ≤ t → ent n (contDens n μ t) ≤ L → firstHit n μ L ≤ t) := by
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ent n (contDens n μ t) ≤ L} with hSdef
  have hSne : S.Nonempty := hne
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hclosed : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le (continuous_ent_contDens n hn μ hsum) continuous_const)
  have hmem : sInf S ∈ S := hclosed.csInf_mem hSne hbdd
  refine ⟨hmem.1, hmem.2, ?_, ?_⟩
  · intro t ht htlt
    have hnot : t ∉ S := notMem_of_lt_csInf htlt hbdd
    by_contra hle
    exact hnot ⟨ht, le_of_not_gt hle⟩
  · intro t ht hle
    exact csInf_le hbdd ⟨ht, hle⟩

/-- **Eq. `T1`, from ANY initial probability law.**  Under the defective MLSI
at `n` (hypothesis `hmlsi`, exactly as in `SectionTwelve.ent_le_after_time`),
the first time `T₁ = inf{t ≥ 0 : H(f_t) ≤ A log(en)}` with `A = 32 C₁ + 1`
satisfies `T₁ ≤ 64 n log(en)`; moreover `H(f_{T₁}) ≤ A log(en)` and
`H(f_t) > A log(en)` for `0 ≤ t < T₁`. -/
theorem firstHit_le_of_prob (n : ℕ) (hn : 1 ≤ n) (C₁ : ℝ)
    (hmlsi : ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f)
    (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) :
    0 ≤ firstHit n μ ((32 * C₁ + 1) * Real.log (Real.exp 1 * n)) ∧
      firstHit n μ ((32 * C₁ + 1) * Real.log (Real.exp 1 * n))
        ≤ 64 * (n : ℝ) * Real.log (Real.exp 1 * n) ∧
      ent n (contDens n μ (firstHit n μ ((32 * C₁ + 1) * Real.log (Real.exp 1 * n))))
        ≤ (32 * C₁ + 1) * Real.log (Real.exp 1 * n) ∧
      ∀ t, 0 ≤ t → t < firstHit n μ ((32 * C₁ + 1) * Real.log (Real.exp 1 * n)) →
        (32 * C₁ + 1) * Real.log (Real.exp 1 * n) < ent n (contDens n μ t) := by
  have hC₁ : 0 ≤ C₁ := C₁_nonneg_of_mlsi n hn C₁ hmlsi
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  set L : ℝ := Real.log (Real.exp 1 * (n : ℝ)) with hLdef
  have hL1 : 1 ≤ L := one_le_log_en_of_pos n hn
  have hlog2n : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  set T : ℝ := 32 * (2 * (n : ℝ) - 1) * Real.log (2 * (n : ℝ)) with hTdef
  have hT0 : 0 ≤ T := by rw [hTdef]; positivity
  -- `T ≤ 64 n log(en)`
  have hTle : T ≤ 64 * (n : ℝ) * L := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hmono : Real.log (2 * (n : ℝ)) ≤ L := by
      rw [hLdef]
      exact Real.log_le_log (by linarith) (by nlinarith)
    rw [hTdef]
    nlinarith [hlog2n, hmono, hnR]
  -- the entropy level is reached at time `T`
  have hhit : ent n (contDens n μ T) ≤ (32 * C₁ + 1) * L := by
    have hdec := ent_contDens_decay_of_prob n hn C₁ hmlsi μ hμ hsum hT0
    have haT : 1 / (32 * (2 * (n : ℝ) - 1)) * T = Real.log (2 * (n : ℝ)) := by
      rw [hTdef]
      field_simp
    have hexpT : Real.exp (-(1 / (32 * (2 * (n : ℝ) - 1)) * T)) = (2 * (n : ℝ))⁻¹ := by
      rw [haT, Real.exp_neg, Real.exp_log h2npos]
    have hH0 : ent n (contDens n μ 0) ≤ 2 * (n : ℝ) := by
      have hf0 : ∀ x, 0 ≤ contDens n μ 0 x := fun x =>
        mul_nonneg (contDist_nonneg n μ hμ le_rfl x) (card_pos_real n).le
      have h1 := ent_le_log_card_of_nonneg n (contDens n μ 0) hf0 (avgOn_contDens n hn μ hsum 0)
      have h2 := log_catalan_le n
      rw [← Bridge.card_dyckWordN] at h2
      have hlog4 : Real.log 4 ≤ 2 := by
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        linarith
      nlinarith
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
  obtain ⟨h0, hat, hbefore, hmin⟩ :=
    firstHit_spec n hn μ hsum ((32 * C₁ + 1) * L) ⟨T, hT0, hhit⟩
  exact ⟨h0, le_trans (hmin T hT0 hhit) hTle, hat, hbefore⟩

/-- **Eq. `T1`** (paper §`sec:mixing`): starting from a POINT MASS `δ_{x₀}`,
under the defective MLSI at `n` (exactly the hypothesis of
`SectionTwelve.ent_le_after_time`), the first time
`T₁ = inf{t ≥ 0 : H(f_t) ≤ A log(en)}`, `A = 32 C₁ + 1`, satisfies
`T₁ ≤ 64 n log(en)`; the level is attained at `T₁` and not before. -/
theorem firstHit_delta_le (n : ℕ) (hn : 1 ≤ n) (C₁ : ℝ)
    (hmlsi : ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f)
    (x₀ : DyckWordN n) :
    0 ≤ firstHit n (deltaR n x₀) ((32 * C₁ + 1) * Real.log (Real.exp 1 * n)) ∧
      firstHit n (deltaR n x₀) ((32 * C₁ + 1) * Real.log (Real.exp 1 * n))
        ≤ 64 * (n : ℝ) * Real.log (Real.exp 1 * n) ∧
      ent n (contDens n (deltaR n x₀)
          (firstHit n (deltaR n x₀) ((32 * C₁ + 1) * Real.log (Real.exp 1 * n))))
        ≤ (32 * C₁ + 1) * Real.log (Real.exp 1 * n) ∧
      ∀ t, 0 ≤ t → t < firstHit n (deltaR n x₀) ((32 * C₁ + 1) * Real.log (Real.exp 1 * n)) →
        (32 * C₁ + 1) * Real.log (Real.exp 1 * n) < ent n (contDens n (deltaR n x₀) t) :=
  firstHit_le_of_prob n hn C₁ hmlsi (deltaR n x₀) (deltaR_nonneg n x₀) (deltaR_sum n x₀)

end PointMass
end DyckCert
