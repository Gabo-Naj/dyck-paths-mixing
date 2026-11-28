/-
LPW Lemma 20.4, Chebyshev input: `Var(Binomial(4m, 1/2)) = m`.
-/
import Dyckcert.UpperBound.LPWEta.Reduce
namespace DyckCert
namespace LPW

open Finset

/-- Pascal's rule summed against a weight `f`. -/
lemma pascal_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), f k * ((n + 1).choose k : ℝ)
      = ∑ k ∈ range (n + 1), (f k + f (k + 1)) * (n.choose k : ℝ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have h1 : ∑ k ∈ range (n + 1), f k * (n.choose k : ℝ)
      = ∑ k ∈ range n, f (k + 1) * (n.choose (k + 1) : ℝ) + f 0 := by
    rw [Finset.sum_range_succ']; simp
  have h2 : ∑ k ∈ range (n + 1), f (k + 1) * (n.choose (k + 1) : ℝ)
      = ∑ k ∈ range n, f (k + 1) * (n.choose (k + 1) : ℝ) := by
    rw [Finset.sum_range_succ]; simp
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

/-- `∑_k (2k − n)² C(n,k) = n 2ⁿ`. -/
lemma var_aux (n : ℕ) :
    ∑ k ∈ range (n + 1), (2 * (k : ℝ) - n) ^ 2 * (n.choose k : ℝ) = (n : ℝ) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := pascal_sum (fun k : ℕ => (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2) n
    beta_reduce at hp
    rw [hp]
    have hc : ∑ k ∈ range (n + 1), (n.choose k : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    have e : ∀ k ∈ range (n + 1),
        ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 + (2 * ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2)
          * ((n.choose k : ℕ) : ℝ)
        = (2 : ℝ) * ((2 * (k : ℝ) - (n : ℝ)) ^ 2 * ((n.choose k : ℕ) : ℝ))
          + (2 : ℝ) * ((n.choose k : ℕ) : ℝ) := by
      intro k _
      push_cast; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih,
      hc]
    push_cast; ring

/-- **(a) proved.** `Var(Binomial(4m, 1/2)) = m`. -/
theorem binVariance : BinVariance := by
  intro m
  have h := var_aux (4 * m)
  have e : ∀ k ∈ range (4 * m + 1), ((k : ℝ) - 2 * m) ^ 2 * binHalf (4 * m) k
      = (1 / (4 * 2 ^ (4 * m))) *
          ((2 * (k : ℝ) - ((4 * m : ℕ) : ℝ)) ^ 2 * ((4 * m).choose k : ℝ)) := by
    intro k _
    unfold binHalf
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, h]
  push_cast
  field_simp

end LPW
end DyckCert
