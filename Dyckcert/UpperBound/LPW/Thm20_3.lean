/-
Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (AMS 2017), Theorem 20.3(ii),
for an arbitrary finite state space and an arbitrary stochastic matrix, following the book's
proof.
-/
import Dyckcert.UpperBound.LPW.Heat
namespace DyckCert
namespace LPW

open Finset
open NormedSpace
open scoped Nat Matrix

universe u

namespace F1

variable {S : Type u} [Fintype S] [DecidableEq S]

/-- The lazy chain as a binomial mixture: `P̃^N = ∑_k P{Bin(N,1/2) = k} P^k`. -/
lemma lazy_pow_entry (P : Matrix S S ℝ) (N : ℕ) (x y : S) :
    (((1 / 2 : ℝ) • (1 + P)) ^ N) x y = ∑ k ∈ range (N + 1), binHalf N k * (P ^ k) x y := by
  rw [smul_pow, add_comm, (Commute.one_right P).add_pow, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
  unfold binHalf
  rw [one_div, inv_pow]
  ring

/-- **Running `P` does not increase the distance to a stationary `π`**:
`‖(A P^m)(x,·) − π‖ ≤ ‖A(x,·) − π‖` (in `ℓ¹`, hence in TV), whenever `πP = π`. -/
lemma sum_abs_mul_pow_sub_le {P : Matrix S S ℝ} (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) {π : S → ℝ} (hπ : π ᵥ* P = π) (A : Matrix S S ℝ) (m : ℕ)
    (x : S) : ∑ y, |(A * P ^ m) x y - π y| ≤ ∑ y, |A x y - π y| := by
  have hπm := vecMul_pow_of_stationary hπ m
  have key : ∀ y, (A * P ^ m) x y - π y = ∑ z, (A x z - π z) * (P ^ m) z y := by
    intro y
    have hy : π y = (π ᵥ* P ^ m) y := by rw [hπm]
    rw [Matrix.mul_apply, hy, Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  calc ∑ y, |(A * P ^ m) x y - π y|
      ≤ ∑ y, ∑ z, |A x z - π z| * (P ^ m) z y := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [key y]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [abs_mul, abs_of_nonneg (stoch_pow_nonneg hP0 m z y)]
    _ = ∑ y, |A x y - π y| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum, stoch_pow_rowsum hP1 m z, mul_one]

/-- **The mixture step** of LPW's proof of Theorem 20.3(ii): `H_m P^m = ∑_k P{Ψ+m=k} P^k`
and `P̃^{4m} = ∑_k P{Y=k} P^k`, so the two rows differ in `ℓ¹` by at most
`∑_k |P{Y=k} − P{Ψ+m=k}| = 2 η_m`. -/
lemma sum_abs_lazy_sub_heat_le {P : Matrix S S ℝ} (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (m : ℕ) (x : S) :
    ∑ y, |(((1 / 2 : ℝ) • (1 + P)) ^ (4 * m)) x y - (heat P m * P ^ m) x y| ≤ 2 * eta m := by
  set N := 4 * m + 1 with hN
  -- the Poisson(m)+m mixture representation of `H_m P^m`
  have hq : ∀ y, HasSum (fun k => poiShift m k * (P ^ k) x y) ((heat P m * P ^ m) x y) := by
    intro y
    rw [← hasSum_nat_add_iff' m]
    have h0 : ∑ i ∈ range m, poiShift m i * (P ^ i) x y = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        unfold poiShift
        rw [if_neg (by omega), zero_mul]
    rw [h0, sub_zero]
    have he : (fun n : ℕ => poiShift m (n + m) * (P ^ (n + m)) x y)
        = fun n => Real.exp (-(m : ℝ)) * ((n ! : ℝ)⁻¹ * (m : ℝ) ^ n) * (P ^ (n + m)) x y := by
      funext n
      unfold poiShift poi
      rw [if_pos (by omega), Nat.add_sub_cancel]
      ring
    rw [he]
    exact hasSum_heat_mul_pow hP0 hP1 (m : ℝ) m x y
  have hnn : ∀ y k, 0 ≤ poiShift m k * (P ^ k) x y := fun y k =>
    mul_nonneg (poiShift_nonneg m k) (stoch_pow_nonneg hP0 k x y)
  -- the tail beyond `4m` is nonnegative
  set R : S → ℝ := fun y => (heat P m * P ^ m) x y - ∑ k ∈ range N, poiShift m k * (P ^ k) x y
    with hR
  have hR0 : ∀ y, 0 ≤ R y := fun y => by
    simp only [hR, sub_nonneg]
    exact sum_le_hasSum (range N) (fun k _ => hnn y k) (hq y)
  -- total mass of `H_m P^m(x,·)` is `1`
  have hmass : ∑ y, (heat P m * P ^ m) x y = 1 := by
    have h1 := hasSum_sum (s := (univ : Finset S)) fun y _ => hq y
    have h2 : (fun k => ∑ y, poiShift m k * (P ^ k) x y) = fun k => poiShift m k := by
      funext k
      rw [← Finset.mul_sum, stoch_pow_rowsum hP1 k x, mul_one]
    rw [h2] at h1
    exact h1.unique (hasSum_poiShift m)
  have hRsum : ∑ y, R y = 1 - ∑ k ∈ range N, poiShift m k := by
    simp only [hR]
    rw [Finset.sum_sub_distrib, hmass, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, stoch_pow_rowsum hP1 k x, mul_one]
  -- pointwise bound
  have hpt : ∀ y, |(((1 / 2 : ℝ) • (1 + P)) ^ (4 * m)) x y - (heat P m * P ^ m) x y|
      ≤ ∑ k ∈ range N, |binHalf (4 * m) k - poiShift m k| * (P ^ k) x y + R y := by
    intro y
    have hL := lazy_pow_entry P (4 * m) x y
    have hsplit : (((1 / 2 : ℝ) • (1 + P)) ^ (4 * m)) x y - (heat P m * P ^ m) x y
        = ∑ k ∈ range N, (binHalf (4 * m) k - poiShift m k) * (P ^ k) x y - R y := by
      rw [hL]
      simp only [hR, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hR0 y)]
    have habs : |∑ k ∈ range N, (binHalf (4 * m) k - poiShift m k) * (P ^ k) x y|
        ≤ ∑ k ∈ range N, |binHalf (4 * m) k - poiShift m k| * (P ^ k) x y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (stoch_pow_nonneg hP0 k x y)]
    linarith
  calc ∑ y, |(((1 / 2 : ℝ) • (1 + P)) ^ (4 * m)) x y - (heat P m * P ^ m) x y|
      ≤ ∑ y, (∑ k ∈ range N, |binHalf (4 * m) k - poiShift m k| * (P ^ k) x y + R y) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ k ∈ range N, |binHalf (4 * m) k - poiShift m k|
          + (1 - ∑ k ∈ range N, poiShift m k) := by
        rw [Finset.sum_add_distrib, hRsum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, stoch_pow_rowsum hP1 k x, mul_one]
    _ = 2 * eta m := by
        unfold eta
        ring

end F1

open F1

/-- **Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, 2nd ed., Theorem 20.3(ii).**

Book: *Let `P` be an irreducible transition matrix, not necessarily aperiodic or reversible.
Let `P̃ = (1/2)(I + P)` be the lazy version of `P`, and let `H_t` be the heat kernel associated
to `P` run at rate `1`. (ii) Let `Y` be a binomial(`4m`, `1/2`) random variable, let `Ψ` be a
Poisson(`m`) random variable, and define `η_m := ‖P{Y ∈ ·} − P{Ψ + m ∈ ·}‖_TV`. Then
`‖P̃^{4m}(x,·) − π‖_TV ≤ ‖H_m(x,·) − π‖_TV + η_m`.*

Formal reading.
* The state space `S` is any finite type; `P` is any real stochastic matrix (nonnegative
  entries, rows summing to `1`).
* `π` is any vector with `πP = π`. The book's `π` is the stationary distribution of the
  irreducible `P`; part (ii) uses only stationarity (not irreducibility, nor even that `π` is a
  probability vector), so this hypothesis is strictly more general.
* `H_t` is the heat kernel as the **matrix exponential** `e^{t(P − I)}` (`NormedSpace.exp` on
  `Matrix S S ℝ`). Its Poisson series `∑_k e^{−t} t^k/k! P^k` is *proved*, not assumed
  (`hasSum_heat_mul_pow`).
* `‖μ − ν‖_TV = (1/2) ∑_y |μ y − ν y|`.
* `η_m` is `DyckCert.LPW.eta m`, the finite-sum form of the same total-variation distance. -/
def Thm20_3_ii : Prop :=
  ∀ (S : Type u) [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → π ᵥ* P = π →
    ∀ (m : ℕ) (x : S),
      (1 / 2 : ℝ) * ∑ y, |(((1 / 2 : ℝ) • (1 + P)) ^ (4 * m)) x y - π y|
        ≤ (1 / 2 : ℝ) * ∑ y, |(NormedSpace.exp ((m : ℝ) • (P - 1))) x y - π y| + eta m

/-- **LPW Theorem 20.3(ii), proved** along the book's lines: `‖H_m P^m(x,·) − π‖ ≤
‖H_m(x,·) − π‖` because further steps of `P` do not increase the distance to `π`; and
`H_m P^m = ∑_k P{Ψ+m=k} P^k`, `P̃^{4m} = ∑_k P{Y=k} P^k`, so the triangle inequality gives
`‖H_m P^m(x,·) − P̃^{4m}(x,·)‖_TV ≤ η_m`. -/
theorem thm20_3_ii : Thm20_3_ii.{u} := by
  intro S _ _ P π hP0 hP1 hπ m x
  have hmix := sum_abs_lazy_sub_heat_le hP0 hP1 m x
  have hcon := sum_abs_mul_pow_sub_le hP0 hP1 hπ (heat P m) m x
  have htri : ∑ y, |(((1 / 2 : ℝ) • (1 + P)) ^ (4 * m)) x y - π y|
      ≤ ∑ y, |(((1 / 2 : ℝ) • (1 + P)) ^ (4 * m)) x y - (heat P m * P ^ m) x y|
        + ∑ y, |(heat P m * P ^ m) x y - π y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
  have hH : heat P m = NormedSpace.exp ((m : ℝ) • (P - 1)) := rfl
  rw [← hH]
  linarith

end LPW
end DyckCert
