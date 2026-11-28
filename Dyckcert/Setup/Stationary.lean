/-
Stationarity of the uniform measure.

The headline lower bound `mixing_lower` (see `Dyckcert/LowerBound/LowerAssembly.lean`)
certifies that the total-variation distance between the law of the chain at
time `t` and the uniform measure `pi'` still exceeds `1/4`.  That statement
only carries the intended meaning — "the chain has not mixed" — once one knows
that `pi'` really is the *stationary* law of `P`.  This file supplies that
missing ingredient:

* `step_step`   — for a fixed proposal pair `(i,j)`, `step n · i j` is an
  involution of `DyckWordN n` (the swap is its own inverse, and the legality
  test is symmetric);
* `P_symm`      — hence `P` is a symmetric matrix;
* `stepDist_pi` — hence the uniform measure is invariant under one step;
* `dist_pi`     — hence it is invariant under any number of steps;
* `pi_stationary_and_not_mixed` — the packaged statement.

No external input is used; everything below is elementary and finite.
-/
import Dyckcert.Setup.Skeleton
import Dyckcert.LowerBound.Drift
import Dyckcert.LowerBound.Concentration
import Dyckcert.SpectralGap.GapUpper
namespace DyckCert

open Finset

/-! ## The one-pair move is an involution -/

/-- For a fixed proposal pair `(i,j)`, applying `step` twice returns to the
starting state.  Either the swap was illegal — and both applications are
rejections — or it was legal, in which case swapping `i,j` back recovers the
original (Dyck!) word, so the reverse move is legal too. -/
lemma step_step (n : ℕ) (x : DyckWordN n) (i j : Fin (2 * n)) :
    step n (step n x i j) i j = x := by
  by_cases h : IsDyck n (swapWord n x.1 i j)
  · rw [step_eq_of_legal x i j h]
    have hback : swapWord n (⟨swapWord n x.1 i j, h⟩ : DyckWordN n).1 i j = x.1 :=
      swapWord_swapWord n x.1 i j
    rw [step_eq_of_legal _ i j (by rw [hback]; exact x.2)]
    exact Subtype.ext hback
  · rw [step_eq_of_illegal x i j h, step_eq_of_illegal x i j h]

/-- The proposal pair `(i,j)` sends `x` to `y` exactly when it sends `y` to
`x`.  Immediate from `step_step`; the self-loop case `x = y` is included. -/
lemma step_eq_comm (n : ℕ) (x y : DyckWordN n) (i j : Fin (2 * n)) :
    step n x i j = y ↔ step n y i j = x := by
  constructor
  · intro h; rw [← h, step_step]
  · intro h; rw [← h, step_step]

/-! ## Symmetry of the transition matrix -/

/-- **The transition matrix is symmetric.**  The two proposal-pair sets
counted by `P n x y` and `P n y x` are literally the same set of pairs, by
`step_eq_comm`. -/
theorem P_symm (n : ℕ) (x y : DyckWordN n) : P n x y = P n y x := by
  have hset :
      (univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          p.1 < p.2 ∧ step n x p.1 p.2 = y)
        = (univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          p.1 < p.2 ∧ step n y p.1 p.2 = x) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => step_eq_comm n x y p.1 p.2
  unfold P
  rw [hset]

/-- Row sums of `P` over the rationals (the `ℝ`-valued `sum_P_eq_one`
transported along the cast). -/
lemma sum_P_eq_one_rat (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    ∑ y, P n x y = 1 := by
  have h := sum_P_eq_one n hn x
  exact_mod_cast h

/-- Column sums of `P` are `1` as well — this is exactly what symmetry buys,
and it is the statement that makes the uniform measure stationary. -/
lemma sum_P_col_eq_one (n : ℕ) (hn : 1 ≤ n) (y : DyckWordN n) :
    ∑ x, P n x y = 1 := by
  rw [Finset.sum_congr rfl fun x _ => P_symm n x y]
  exact sum_P_eq_one_rat n hn y

/-! ## Stationarity of the uniform measure -/

/-- **The uniform measure is stationary**: one step of the chain leaves `pi'`
unchanged.  Indeed `(pi' P)(y) = Σ_x (1/M)·P(x,y) = (1/M)·Σ_x P(y,x) = 1/M`,
the middle equality being `P_symm` and the last `sum_P_eq_one`. -/
theorem stepDist_pi (n : ℕ) (hn : 1 ≤ n) : stepDist n (pi' n) = pi' n := by
  funext y
  have h : stepDist n (pi' n) y
      = (1 / (Fintype.card (DyckWordN n) : ℚ)) * ∑ x, P n x y := by
    simp only [stepDist, pi', Finset.mul_sum]
  rw [h, sum_P_col_eq_one n hn y, mul_one]
  rfl

/-- The uniform measure is invariant under any number of steps. -/
theorem dist_pi (n : ℕ) (hn : 1 ≤ n) (t : ℕ) : dist n (pi' n) t = pi' n := by
  induction t with
  | zero => simp [dist]
  | succ t ih =>
    simp only [dist, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, stepDist_pi n hn]

/-! ## What this means for the headline theorem -/

/-- **The measure `pi'` appearing in `mixing_lower` is the genuine stationary
law of the chain.**

`mixing_lower` (in `Dyckcert/LowerBound/LowerAssembly.lean`) certifies that for `t` below
`(1/2 − ε)·n·log n` the total-variation distance `tvDist (dist (delta x₀) t)
(pi' n)` still exceeds `1/4`.  On its own that is a statement about the
distance to *some* fixed measure.  Combined with the theorem below — `pi' n` is
fixed by `stepDist`, hence by `dist` for every `t` (`dist_pi`) — it says what
the paper claims: the chain has not yet approached its own equilibrium, i.e.
the mixing time is genuinely at least `(1/2 − ε)·n·log n`.

The proof is `stepDist_pi`, which in turn rests only on `P_symm`: the chain is
a symmetric (reversible, doubly stochastic) Markov chain, so its stationary
distribution is uniform. -/
theorem pi_stationary_and_not_mixed (n : ℕ) (hn : 1 ≤ n) :
    stepDist n (pi' n) = pi' n :=
  stepDist_pi n hn

end DyckCert
