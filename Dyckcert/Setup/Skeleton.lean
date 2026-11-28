/-
Basic definitions for "The Mixing Time of the (lazy) Random Transposition Chain
on Dyck Paths": heights, Dyck words, the transposition chain `P` and its
iterates, the uniform law, point masses and total-variation distance.

Everything is elementary/finite: words are functions `Fin (2n) → Bool`
(`true` = U), the chain is a rational stochastic matrix, total-variation
distance is a finite sum. No measure theory needed.
-/
import Mathlib

namespace DyckCert

open Finset

variable (n : ℕ)

/-- Height of the walk after `k` steps: #U's − #D's among positions `< k`. -/
def height (w : Fin (2 * n) → Bool) (k : ℕ) : ℤ :=
  ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < k ∧ w i = true).card : ℤ) -
  ((univ.filter fun i : Fin (2 * n) => (i : ℕ) < k ∧ w i = false).card : ℤ)

/-- Dyck condition: all partial heights nonnegative and total height zero. -/
def IsDyck (w : Fin (2 * n) → Bool) : Prop :=
  (∀ k ≤ 2 * n, 0 ≤ height n w k) ∧ height n w (2 * n) = 0

instance : DecidablePred (IsDyck n) := fun _ => by
  unfold IsDyck; infer_instance

/-- The state space: Dyck words of semilength `n`. -/
def DyckWordN := {w : Fin (2 * n) → Bool // IsDyck n w}

instance : Fintype (DyckWordN n) := by unfold DyckWordN; infer_instance
instance : DecidableEq (DyckWordN n) := by unfold DyckWordN; infer_instance

/-- Transpose coordinates `i` and `j`. -/
def swapWord (w : Fin (2 * n) → Bool) (i j : Fin (2 * n)) : Fin (2 * n) → Bool :=
  w ∘ Equiv.swap i j

/-- One proposed move: swap positions `i,j`, rejecting if the result is not
Dyck (rejection = stay put). -/
def step (x : DyckWordN n) (i j : Fin (2 * n)) : DyckWordN n :=
  if h : IsDyck n (swapWord n x.1 i j) then ⟨_, h⟩ else x

/-- Number of proposal pairs: `N_n = n(2n−1)`. -/
def numPairs : ℕ := n * (2 * n - 1)

/-- Transition matrix of the chain, with rational entries. -/
def P (x y : DyckWordN n) : ℚ :=
  ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
      p.1 < p.2 ∧ step n x p.1 p.2 = y).card : ℚ) / numPairs n

/-- Distribution after one step. -/
def stepDist (μ : DyckWordN n → ℚ) : DyckWordN n → ℚ :=
  fun y => ∑ x, μ x * P n x y

/-- Distribution after `t` steps started from `μ`. -/
def dist (μ : DyckWordN n → ℚ) (t : ℕ) : DyckWordN n → ℚ :=
  (stepDist n)^[t] μ

/-- Uniform (stationary) distribution. -/
def pi' : DyckWordN n → ℚ := fun _ => 1 / (Fintype.card (DyckWordN n))

/-- Total-variation distance. -/
def tvDist (μ ν : DyckWordN n → ℚ) : ℚ :=
  (∑ x, |μ x - ν x|) / 2

/-- Point mass. -/
def delta (x₀ : DyckWordN n) : DyckWordN n → ℚ :=
  fun x => if x = x₀ then 1 else 0

end DyckCert
