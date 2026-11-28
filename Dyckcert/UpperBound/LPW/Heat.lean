/-
Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, 2nd ed., §20.2: elementary facts about
stochastic matrices and the heat kernel `H_t = e^{t(P − I)}` (the matrix exponential), in
particular its Poisson representation `H_t(x,y) = ∑_k e^{-t} t^k/k! · P^k(x,y)`.
-/
import Dyckcert.UpperBound.LPWStatements
namespace DyckCert
namespace LPW
/-! Helper lemmas live in the namespace `DyckCert.LPW.F1`. -/
namespace F1

open Finset
open NormedSpace
open scoped Nat Matrix

universe u

variable {S : Type u} [Fintype S] [DecidableEq S]

/-! ## Powers of a stochastic matrix -/

lemma stoch_pow_nonneg {P : Matrix S S ℝ} (hP0 : ∀ x y, 0 ≤ P x y) (k : ℕ) :
    ∀ x y, 0 ≤ (P ^ k) x y := by
  induction k with
  | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hP0 z y)

lemma stoch_pow_rowsum {P : Matrix S S ℝ} (hP1 : ∀ x, ∑ y, P x y = 1) (k : ℕ) :
    ∀ x, ∑ y, (P ^ k) x y = 1 := by
  induction k with
  | zero => intro x; simp [Matrix.one_apply]
  | succ k ih =>
      intro x
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hP1, mul_one]
      exact ih x

lemma stoch_pow_le_one {P : Matrix S S ℝ} (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (k : ℕ) (x y : S) : (P ^ k) x y ≤ 1 := by
  rw [← stoch_pow_rowsum hP1 k x]
  exact Finset.single_le_sum (fun z _ => stoch_pow_nonneg hP0 k x z) (Finset.mem_univ y)

lemma vecMul_pow_of_stationary {P : Matrix S S ℝ} {π : S → ℝ} (hπ : π ᵥ* P = π) (k : ℕ) :
    π ᵥ* (P ^ k) = π := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ]

/-! ## The exponential series, entrywise -/

lemma summable_expSeries_entry {P : Matrix S S ℝ} (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (t : ℝ) (x y : S) :
    Summable fun n : ℕ => (n ! : ℝ)⁻¹ * t ^ n * (P ^ n) x y := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_inv, Nat.abs_cast]
  have h0 := stoch_pow_nonneg hP0 n x y
  have h1 := stoch_pow_le_one hP0 hP1 n x y
  rw [abs_of_nonneg h0, div_eq_mul_inv, mul_comm (|t| ^ n)]
  have : 0 ≤ (n ! : ℝ)⁻¹ * |t| ^ n := by positivity
  nlinarith

lemma expSeries_entry (P : Matrix S S ℝ) (t : ℝ) (n : ℕ) (x y : S) :
    ((n ! : ℝ)⁻¹ • (t • P) ^ n) x y = (n ! : ℝ)⁻¹ * t ^ n * (P ^ n) x y := by
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The exponential series of `t • P` converges (entrywise) to `exp (t • P)`. -/
lemma hasSum_exp_smul {P : Matrix S S ℝ} (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (t : ℝ) :
    HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ • (t • P) ^ n) (exp (t • P)) := by
  rw [exp_eq_tsum ℝ]
  refine Summable.hasSum ?_
  refine Pi.summable.mpr fun x => Pi.summable.mpr fun y => ?_
  simp_rw [expSeries_entry]
  exact summable_expSeries_entry hP0 hP1 t x y

/-! ## The heat kernel and its Poisson representation -/

/-- The heat kernel of `P` run at rate `1`: the matrix exponential `H_t = e^{t(P − I)}`. -/
noncomputable def heat (P : Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ := exp (t • (P - 1))

lemma exp_smul_one (r : ℝ) : exp (r • (1 : Matrix S S ℝ)) = Real.exp r • (1 : Matrix S S ℝ) := by
  have h : r • (1 : Matrix S S ℝ) = Matrix.diagonal (fun _ => r) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h, Matrix.exp_diagonal, Pi.exp_def]
  ext i j
  by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]

/-- `e^{t(P − I)} = e^{−t} e^{tP}`. -/
lemma heat_eq (P : Matrix S S ℝ) (t : ℝ) : heat P t = Real.exp (-t) • exp (t • P) := by
  unfold heat
  have h : t • (P - 1) = t • P + (-t) • (1 : Matrix S S ℝ) := by
    rw [smul_sub, neg_smul]; abel
  have hc : Commute (t • P) ((-t) • (1 : Matrix S S ℝ)) :=
    ((Commute.one_right P).smul_left t).smul_right (-t)
  rw [h, Matrix.exp_add_of_commute _ _ hc, exp_smul_one, mul_smul_comm, mul_one]

/-- **Poisson representation of `H_t P^m`**, entrywise:
`(H_t P^m)(x,y) = ∑_n e^{−t} t^n/n! · P^{n+m}(x,y)`. -/
lemma hasSum_heat_mul_pow {P : Matrix S S ℝ} (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (t : ℝ) (m : ℕ) (x y : S) :
    HasSum (fun n : ℕ => Real.exp (-t) * ((n ! : ℝ)⁻¹ * t ^ n) * (P ^ (n + m)) x y)
      ((heat P t * P ^ m) x y) := by
  have h1 := ((hasSum_exp_smul hP0 hP1 t).mul_right (P ^ m)).const_smul (Real.exp (-t))
  rw [← smul_mul_assoc, ← heat_eq] at h1
  have h2 := Pi.hasSum.mp (Pi.hasSum.mp h1 x) y
  convert h2 using 1
  funext n
  rw [smul_pow, Matrix.smul_apply, smul_mul_assoc, smul_mul_assoc, ← pow_add,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The Poisson(`λ`) weights sum to `1`. -/
lemma hasSum_poi (lam : ℝ) : HasSum (fun k : ℕ => poi lam k) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have he : (fun k : ℕ => poi lam k) = fun i => Real.exp (-lam) * (lam ^ i / (i ! : ℝ)) := by
    funext k
    unfold poi
    ring
  rw [he]
  exact h

/-- The weights of `Poisson(m) + m` sum to `1`. -/
lemma hasSum_poiShift (m : ℕ) : HasSum (fun k : ℕ => poiShift m k) 1 := by
  rw [← hasSum_nat_add_iff' m]
  have h0 : ∑ i ∈ range m, poiShift m i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      unfold poiShift
      rw [if_neg (by omega)]
  rw [h0, sub_zero]
  have he : (fun n : ℕ => poiShift m (n + m)) = fun n => poi (m : ℝ) n := by
    funext n
    unfold poiShift
    rw [if_pos (by omega), Nat.add_sub_cancel]
  rw [he]
  exact hasSum_poi (m : ℝ)

lemma poi_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ poi lam k := by
  unfold poi; positivity

lemma poiShift_nonneg (m k : ℕ) : 0 ≤ poiShift m k := by
  unfold poiShift
  split
  · exact poi_nonneg (Nat.cast_nonneg m) _
  · exact le_rfl

end F1
end LPW
end DyckCert
