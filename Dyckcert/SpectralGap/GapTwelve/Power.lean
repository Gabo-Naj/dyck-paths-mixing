/-
From Lipschitz decay to an `L²` bound, for a self-adjoint
operator (paper: "Applying the Lipschitz bound to each nonconstant eigenfunction shows
that the norm of `K` on centered functions is at most `1/3`").

We avoid the spectral theorem: for a self-adjoint `K`, `‖Kφ‖^{2^j} ≤ ‖φ‖^{2^j−1} ‖K^{2^j} φ‖`
(Cauchy–Schwarz, iterated), so geometric decay of `‖K^N φ‖` at rate `θ` forces
`‖Kφ‖ ≤ θ ‖φ‖`.  Norms are written squared.
-/
import Dyckcert.SpectralGap.GapTwelve.Contract
namespace DyckCert
namespace GapTwelve

open Finset

section Power

variable {ι : Type*} [Fintype ι] (H : ι → ℤ)

/-- The `L²` pairing of two height functions under the uniform law. -/
noncomputable def ip (φ ψ : ℤ → ℝ) : ℝ := ∑ x, φ (H x) * ψ (H x)

lemma ip_self_nonneg (φ : ℤ → ℝ) : 0 ≤ ip H φ φ :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma ip_cs (φ ψ : ℤ → ℝ) : ip H φ ψ ^ 2 ≤ ip H φ φ * ip H ψ ψ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => φ (H x)) (fun x => ψ (H x))
  simp only [sq] at h ⊢
  exact h

/-- Self-adjointness for the pairing `ip H`. -/
def SelfAdj (K : (ℤ → ℝ) → (ℤ → ℝ)) : Prop := ∀ φ ψ, ip H φ (K ψ) = ip H (K φ) ψ

variable {H}

lemma selfAdj_iterate {K : (ℤ → ℝ) → (ℤ → ℝ)} (hK : SelfAdj H K) :
    ∀ N : ℕ, SelfAdj H (K^[N])
  | 0 => fun φ ψ => rfl
  | N + 1 => fun φ ψ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hK,
      selfAdj_iterate hK N]

lemma sq_step {T : (ℤ → ℝ) → (ℤ → ℝ)} (hT : SelfAdj H T) (φ : ℤ → ℝ) :
    ip H (T φ) (T φ) ^ 2 ≤ ip H φ φ * ip H (T (T φ)) (T (T φ)) := by
  rw [← hT φ (T φ)]
  exact ip_cs H φ (T (T φ))

/-- The iterated Cauchy–Schwarz inequality. -/
lemma pow_two_bound {K : (ℤ → ℝ) → (ℤ → ℝ)} (hK : SelfAdj H K) (φ : ℤ → ℝ) :
    ∀ j : ℕ, ip H (K φ) (K φ) ^ (2 ^ j)
      ≤ ip H φ φ ^ (2 ^ j - 1) * ip H (K^[2 ^ j] φ) (K^[2 ^ j] φ)
  | 0 => by simp
  | j + 1 => by
    have ih := pow_two_bound hK φ j
    set N := 2 ^ j with hN
    have hN1 : 1 ≤ N := Nat.one_le_two_pow
    set T := K^[N] with hT
    have hTsa : SelfAdj H T := selfAdj_iterate hK N
    have hstep := sq_step hTsa φ
    have hq0 := ip_self_nonneg H φ
    have hq1 := ip_self_nonneg H (K φ)
    have hqT := ip_self_nonneg H (T φ)
    have hTT : T (T φ) = K^[2 ^ (j + 1)] φ := by
      rw [hT, ← Function.iterate_add_apply, pow_succ, ← hN, mul_two]
    rw [← hTT]
    have hsq : (ip H (K φ) (K φ) ^ N) ^ 2 ≤ (ip H φ φ ^ (N - 1) * ip H (T φ) (T φ)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hq1 _) ih 2
    have e1 : ip H (K φ) (K φ) ^ (2 ^ (j + 1)) = (ip H (K φ) (K φ) ^ N) ^ 2 := by
      rw [← pow_mul, pow_succ, ← hN]
    have e2 : ip H φ φ ^ (2 ^ (j + 1) - 1)
        = (ip H φ φ ^ (N - 1)) ^ 2 * ip H φ φ := by
      rw [← pow_mul, ← pow_succ, pow_succ 2 j, ← hN]
      congr 1
      omega
    rw [e1, e2]
    calc (ip H (K φ) (K φ) ^ N) ^ 2
        ≤ (ip H φ φ ^ (N - 1) * ip H (T φ) (T φ)) ^ 2 := hsq
      _ = (ip H φ φ ^ (N - 1)) ^ 2 * ip H (T φ) (T φ) ^ 2 := by ring
      _ ≤ (ip H φ φ ^ (N - 1)) ^ 2 * (ip H φ φ * ip H (T (T φ)) (T (T φ))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (ip H φ φ ^ (N - 1)) ^ 2 * ip H φ φ * ip H (T (T φ)) (T (T φ)) := by ring

/-- **Geometric decay of the iterates forces an operator-norm bound.** -/
theorem norm_le_of_decay {K : (ℤ → ℝ) → (ℤ → ℝ)} (hK : SelfAdj H K) (φ : ℤ → ℝ)
    {s C : ℝ} (hs : 0 < s) (hdec : ∀ N : ℕ, ip H (K^[N] φ) (K^[N] φ) ≤ C * s ^ N) :
    ip H (K φ) (K φ) ≤ s * ip H φ φ := by
  set q0 := ip H φ φ with hq0d
  set q1 := ip H (K φ) (K φ) with hq1d
  have hq0 : 0 ≤ q0 := ip_self_nonneg H φ
  have hq1 : 0 ≤ q1 := ip_self_nonneg H (K φ)
  by_contra hcon
  push Not at hcon
  rcases eq_or_lt_of_le hq0 with h0 | h0
  · -- `φ = 0` in `L²`: then `Kφ = 0` too
    have h1 := pow_two_bound hK φ 1
    rw [← hq0d, ← hq1d, ← h0, pow_one, zero_pow (by norm_num), zero_mul] at h1
    rw [← h0, mul_zero] at hcon
    nlinarith
  · set t := q1 / (s * q0) with ht
    have hsq0 : 0 < s * q0 := mul_pos hs h0
    have ht1 : 1 < t := by rw [ht, lt_div_iff₀ hsq0]; linarith
    have hbound : ∀ j : ℕ, t ^ (2 ^ j) ≤ C / q0 := by
      intro j
      have hp := pow_two_bound hK φ j
      rw [← hq0d, ← hq1d] at hp
      have hd := hdec (2 ^ j)
      set N := 2 ^ j
      have hN1 : 1 ≤ N := Nat.one_le_two_pow
      have hq0N : q0 ^ N = q0 ^ (N - 1) * q0 := by
        rw [← pow_succ]; congr 1; omega
      have h2 : q1 ^ N ≤ q0 ^ (N - 1) * (C * s ^ N) :=
        le_trans hp (mul_le_mul_of_nonneg_left hd (pow_nonneg hq0 _))
      rw [ht, div_pow, mul_pow, div_le_div_iff₀ (by positivity) h0, hq0N]
      have hpos : 0 < q0 ^ (N - 1) := pow_pos h0 _
      nlinarith [pow_pos hs N]
    -- Bernoulli: `t^N ≥ 1 + N (t − 1)` is unbounded along `N = 2^j`
    obtain ⟨j, hj⟩ := exists_nat_gt (C / q0 / (t - 1))
    have hb := hbound j
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ t - 1 by linarith) (2 ^ j)
    rw [add_sub_cancel] at hbern
    have hjN : (j : ℝ) < (2 ^ j : ℕ) := by exact_mod_cast Nat.lt_two_pow_self
    have ht0 : 0 < t - 1 := by linarith
    have : C / q0 < (2 ^ j : ℕ) * (t - 1) := by
      rw [div_lt_iff₀ ht0] at hj
      nlinarith
    push_cast at this hbern
    linarith

end Power

end GapTwelve
end DyckCert
