/-
Paper §`sec:corr`: the quantitative two-end correlation bound.

Builds on `Dyckcert.TowardsUpperBound.Bridge` (the counting layer: `ballot`, `bridge`,
`ballot_closed`, `bridge_reflection`, `barR_boundary_antitone`,
`mixed_difference_identity`).

Contents:
* `barR` — the balanced correlation ratio `Rbar(h,k)` of paper eq. `eq:RtobarR`.
* `piX_mul_eq`, `barPiX_le_piX`, `piXY_le` — the comparison with the
  unconstrained balanced measure, paper eq. `eq:pibarcomp`.
* `Rratio_le` — paper eq. `eq:RtobarR`: `R(x,y) ≤ (n+1)·Rbar(h,k)`.
* `barR_mixed_identity`, `F_mixed_le` - the mixed second difference.
* `barR_antitone_h`, `barR_antitone_k` — the boundary monotonicity.
* `corner_nat`, `barR_corner_le`, `F_corner_le` - the corner estimate.
* `rect_sum_le`, `log_barR_le`, `log_Rratio_le` - the assembly, eqs. `eq:corrbound`
  (with a weaker corner constant; the exact form is `corrbound` in `CorrExact.lean`)
  and `eq:Rfinal`.
-/
import Dyckcert.TowardsUpperBound.Bridge
namespace DyckCert

open Finset

namespace Correlation

open Bridge

/-! ## The balanced measure and the ratio `Rbar`

Throughout, `n` is the semilength, `q` the number of up-steps still available
after the prefix, and `N` the bridge parameter.  Paper eq. `eq:qN` sets `q = n - m`,
`N = n - 2m`; those relations are only needed for the boundary monotonicity
and the corner estimate, so they are hypotheses there rather than part of the
definitions. -/

/-- `bar π_X(x) = C(2q+h, q) / C(2n,n)`: the prefix marginal under the uniform
measure on **all** balanced words. -/
noncomputable def barPiX (n q h : ℕ) : ℚ :=
  ((2 * q + h).choose q : ℚ) / ((2 * n).choose n : ℚ)

/-- `bar π_XY(x,y) = C(2N+h+k, N+k) / C(2n,n)`: the joint two-end marginal
under the uniform measure on all balanced words. -/
noncomputable def barPiXY (n N h k : ℕ) : ℚ :=
  ((2 * N + h + k).choose (N + k) : ℚ) / ((2 * n).choose n : ℚ)

/-- `π_X(x) = B_q(h) / C_n` (paper eq. `eq:marginals`); see `Bridge.piX_eq`. -/
noncomputable def piX (n q h : ℕ) : ℚ := (ballot q h : ℚ) / (catalan n : ℚ)

/-- `π_XY(x,y) = G_N(h,k) / C_n` (paper eq. `eq:marginals`); see `Bridge.piXY_eq`. -/
noncomputable def piXY (n N h k : ℕ) : ℚ := (bridge N h k : ℚ) / (catalan n : ℚ)

/-- The **balanced correlation ratio** `Rbar(h,k)` of paper eq. `eq:RtobarR`:
`C(2n,n)·C(2N+h+k, N+k) / (C(2q+h,q)·C(2q+k,q))`. -/
noncomputable def barR (n q N h k : ℕ) : ℚ :=
  (((2 * n).choose n : ℚ) * ((2 * N + h + k).choose (N + k) : ℚ)) /
    (((2 * q + h).choose q : ℚ) * ((2 * q + k).choose q : ℚ))

/-- The **stationary correlation ratio** `R(x,y)` of paper eq. `eq:Rdef`. -/
noncomputable def Rratio (n q N h k : ℕ) : ℚ :=
  piXY n N h k / (piX n q h * piX n q k)

/-! ### Positivity -/

lemma choose_pos_aux (q h : ℕ) : 0 < (2 * q + h).choose q :=
  Nat.choose_pos (by omega)

lemma centralBinom_pos' (n : ℕ) : 0 < (2 * n).choose n := Nat.choose_pos (by omega)

lemma ballot_pos (q h : ℕ) : 0 < ballot q h := by
  have hc := ballot_closed q h
  have hp := choose_pos_aux q h
  rcases Nat.eq_zero_or_pos (ballot q h) with h0 | h0
  · rw [h0, Nat.mul_zero] at hc
    have : 0 < (h + 1) * ((2 * q + h).choose q) := Nat.mul_pos (by omega) hp
    omega
  · exact h0

lemma catalan_pos' (n : ℕ) : 0 < catalan n := by
  have := succ_mul_catalan_eq_centralBinom n
  have h2 : 0 < n.centralBinom := Nat.centralBinom_pos n
  rcases Nat.eq_zero_or_pos (catalan n) with h0 | h0
  · rw [h0, Nat.mul_zero] at this; omega
  · exact h0

lemma piX_pos (n q h : ℕ) : 0 < piX n q h := by
  have h1 : (0 : ℚ) < (ballot q h : ℚ) := by exact_mod_cast ballot_pos q h
  have h2 : (0 : ℚ) < (catalan n : ℚ) := by exact_mod_cast catalan_pos' n
  exact div_pos h1 h2

lemma barPiX_pos (n q h : ℕ) : 0 < barPiX n q h := by
  have h1 : (0 : ℚ) < ((2 * q + h).choose q : ℚ) := by exact_mod_cast choose_pos_aux q h
  have h2 : (0 : ℚ) < ((2 * n).choose n : ℚ) := by exact_mod_cast centralBinom_pos' n
  exact div_pos h1 h2

lemma barR_pos (n q N h k : ℕ) : 0 < barR n q N h k := by
  have h1 : (0 : ℚ) < ((2 * n).choose n : ℚ) := by exact_mod_cast centralBinom_pos' n
  have h2 : (0 : ℚ) < ((2 * N + h + k).choose (N + k) : ℚ) := by
    exact_mod_cast Nat.choose_pos (show N + k ≤ 2 * N + h + k by omega)
  have h3 : (0 : ℚ) < ((2 * q + h).choose q : ℚ) := by exact_mod_cast choose_pos_aux q h
  have h4 : (0 : ℚ) < ((2 * q + k).choose q : ℚ) := by exact_mod_cast choose_pos_aux q k
  exact div_pos (mul_pos h1 h2) (mul_pos h3 h4)

/-! ## Target 1: comparison with the unconstrained balanced measure

Paper eq. `eq:pibarcomp`:
`π_X(x)/bar π_X(x) = (n+1)(h+1)/(q+h+1) ≥ 1` and `π_XY ≤ (n+1)·bar π_XY`. -/

/-- The exact prefix comparison, in cleared-denominator form:
`(q+h+1)·π_X = (n+1)(h+1)·bar π_X`.  This is paper eq. `eq:pibarcomp`, first
identity. -/
theorem piX_mul_eq (n q h : ℕ) :
    (q + h + 1 : ℚ) * piX n q h = ((n : ℚ) + 1) * (h + 1) * barPiX n q h := by
  have hcat : ((n : ℚ) + 1) * (catalan n : ℚ) = ((2 * n).choose n : ℚ) := by
    have := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast congrArg (fun t : ℕ => (t : ℚ)) this
  have hcatne : ((catalan n : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < (catalan n : ℚ) := by exact_mod_cast catalan_pos' n
    exact ne_of_gt this
  have hbne : (((2 * n).choose n : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((2 * n).choose n : ℚ) := by exact_mod_cast centralBinom_pos' n
    exact ne_of_gt this
  have hball : ((q : ℚ) + h + 1) * (ballot q h : ℚ)
      = ((h : ℚ) + 1) * ((2 * q + h).choose q : ℚ) := by
    have := ballot_closed q h
    exact_mod_cast congrArg (fun t : ℕ => (t : ℚ)) this
  rw [piX, barPiX, ← hcat]
  field_simp
  linarith [hball]

/-- `bar π_X(x) ≤ π_X(x)` whenever `q ≤ n`: the Dyck-conditioned prefix
marginal dominates the balanced one (paper eq. `eq:pibarcomp`, the `≥ 1`). -/
theorem barPiX_le_piX (n q h : ℕ) (hq : q ≤ n) : barPiX n q h ≤ piX n q h := by
  have hkey := piX_mul_eq n q h
  have hpos : (0 : ℚ) < (q : ℚ) + h + 1 := by positivity
  have hb : (0 : ℚ) < barPiX n q h := barPiX_pos n q h
  have hqn : ((q : ℚ) + h + 1) ≤ ((n : ℚ) + 1) * (h + 1) := by
    have : (q : ℚ) ≤ (n : ℚ) := by exact_mod_cast hq
    nlinarith [Nat.cast_nonneg (α := ℚ) h, Nat.cast_nonneg (α := ℚ) n]
  nlinarith [hkey, hb, hpos, hqn]

/-- Dropping the nonnegativity constraint on the bridge only increases the
count: `G_N(h,k) ≤ C(2N+h+k, N+k)`. -/
theorem bridge_le_choose (N h k : ℕ) :
    bridge N h k ≤ (2 * N + h + k).choose (N + k) := by
  have := bridge_reflection N h k; omega

/-- `π_XY(x,y) ≤ (n+1)·bar π_XY(x,y)` (paper eq. `eq:pibarcomp`, second inequality). -/
theorem piXY_le (n N h k : ℕ) :
    piXY n N h k ≤ ((n : ℚ) + 1) * barPiXY n N h k := by
  have hcat : ((n : ℚ) + 1) * (catalan n : ℚ) = ((2 * n).choose n : ℚ) := by
    have := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast congrArg (fun t : ℕ => (t : ℚ)) this
  have hcatpos : (0 : ℚ) < (catalan n : ℚ) := by exact_mod_cast catalan_pos' n
  have hle : (bridge N h k : ℚ) ≤ ((2 * N + h + k).choose (N + k) : ℚ) := by
    exact_mod_cast bridge_le_choose N h k
  have hnpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  rw [piXY, barPiXY, ← hcat, div_le_iff₀ hcatpos]
  have hsimp : ((n : ℚ) + 1) *
      (((2 * N + h + k).choose (N + k) : ℚ) / (((n : ℚ) + 1) * (catalan n : ℚ)))
      * (catalan n : ℚ) = ((2 * N + h + k).choose (N + k) : ℚ) := by
    field_simp
  rw [hsimp]
  exact hle

/-- `Rbar` is the correlation ratio of the balanced measure. -/
theorem barR_eq_balanced_ratio (n q N h k : ℕ) :
    barR n q N h k = barPiXY n N h k / (barPiX n q h * barPiX n q k) := by
  have h1 : (((2 * n).choose n : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((2 * n).choose n : ℚ) := by exact_mod_cast centralBinom_pos' n
    exact ne_of_gt this
  have h3 : (((2 * q + h).choose q : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((2 * q + h).choose q : ℚ) := by exact_mod_cast choose_pos_aux q h
    exact ne_of_gt this
  have h4 : (((2 * q + k).choose q : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((2 * q + k).choose q : ℚ) := by exact_mod_cast choose_pos_aux q k
    exact ne_of_gt this
  rw [barR, barPiXY, barPiX, barPiX]
  field_simp

/-- **Paper eq. `eq:RtobarR`**: `R(x,y) ≤ (n+1)·Rbar(h,k)`.  The Dyck-conditioned
prefix marginals only get bigger than the balanced ones, and the joint
marginal only gets `(n+1)` times bigger. -/
theorem Rratio_le (n q N h k : ℕ) (hq : q ≤ n) :
    Rratio n q N h k ≤ ((n : ℚ) + 1) * barR n q N h k := by
  have hbh := barPiX_pos n q h
  have hbk := barPiX_pos n q k
  have hph := barPiX_le_piX n q h hq
  have hpk := barPiX_le_piX n q k hq
  have hnum := piXY_le n N h k
  have hnn : (0 : ℚ) ≤ ((n : ℚ) + 1) * barPiXY n N h k := by
    refine le_trans ?_ hnum
    rw [piXY]
    have h1 : (0 : ℚ) ≤ (bridge N h k : ℚ) := by positivity
    have h2 : (0 : ℚ) < (catalan n : ℚ) := by exact_mod_cast catalan_pos' n
    positivity
  calc Rratio n q N h k
      ≤ (((n : ℚ) + 1) * barPiXY n N h k) / (barPiX n q h * barPiX n q k) := by
        rw [Rratio]
        gcongr
        · exact le_of_lt (piX_pos n q h)
    _ = ((n : ℚ) + 1) * barR n q N h k := by
        rw [barR_eq_balanced_ratio]; ring

/-! ## Target 3: boundary monotonicity, `Δ_h log Rbar(h,0) ≤ 0` -/

private lemma div_le_div_of_nat {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [div_le_div_iff₀ hb' hd']
  exact_mod_cast h

/-- `barR` written as a ratio of two natural numbers. -/
lemma barR_eq_nat_div (n q N h k : ℕ) :
    barR n q N h k =
      (((2 * n).choose n * (2 * N + h + k).choose (N + k) : ℕ) : ℚ) /
        ((((2 * q + h).choose q) * ((2 * q + k).choose q) : ℕ) : ℚ) := by
  rw [barR]; push_cast; ring

/-- **Boundary monotonicity in `h`** (proof of Lemma `lem:corr`, `Δ_h F(h,0) ≤ 0`).  With
`q = N + m` the denominator of the forward difference exceeds the numerator by
exactly `m(h+1) ≥ 0`, so `Rbar(h+1,0) ≤ Rbar(h,0)`. -/
theorem barR_antitone_h (n N m h : ℕ) :
    barR n (N + m) N (h + 1) 0 ≤ barR n (N + m) N h 0 := by
  rw [barR_eq_nat_div, barR_eq_nat_div]
  refine div_le_div_of_nat (Nat.mul_pos (choose_pos_aux _ _) (choose_pos_aux _ _))
    (Nat.mul_pos (choose_pos_aux _ _) (choose_pos_aux _ _)) ?_
  have key := barR_boundary_antitone N m h
  have e1 : 2 * N + (h + 1) + 0 = 2 * N + h + 1 := by omega
  have e2 : 2 * N + h + 0 = 2 * N + h := by omega
  have e3 : N + 0 = N := by omega
  rw [e1, e2, e3]
  calc (2 * n).choose n * (2 * N + h + 1).choose N *
        ((2 * (N + m) + h).choose (N + m) * (2 * (N + m) + 0).choose (N + m))
      = ((2 * N + h + 1).choose N * (2 * (N + m) + h).choose (N + m)) *
          ((2 * n).choose n * (2 * (N + m) + 0).choose (N + m)) := by ring
    _ ≤ ((2 * N + h).choose N * (2 * (N + m) + h + 1).choose (N + m)) *
          ((2 * n).choose n * (2 * (N + m) + 0).choose (N + m)) :=
        Nat.mul_le_mul_right _ key
    _ = (2 * n).choose n * (2 * N + h).choose N *
          ((2 * (N + m) + (h + 1)).choose (N + m) *
            (2 * (N + m) + 0).choose (N + m)) := by
        rw [show 2 * (N + m) + (h + 1) = 2 * (N + m) + h + 1 from by omega]; ring

/-- Symmetry of `Rbar` in its two height arguments. -/
lemma barR_symm (n q N h k : ℕ) : barR n q N h k = barR n q N k h := by
  have e : (2 * N + h + k).choose (N + k) = (2 * N + k + h).choose (N + h) := by
    have hsy : (2 * N + h + k).choose (2 * N + h + k - (N + k))
        = (2 * N + h + k).choose (N + k) := Nat.choose_symm (by omega)
    rw [show 2 * N + h + k - (N + k) = N + h from by omega] at hsy
    rw [← hsy, show 2 * N + k + h = 2 * N + h + k from by omega]
  rw [barR, barR, e]; ring

/-- **Boundary monotonicity in `k`**: `Rbar(0,k+1) ≤ Rbar(0,k)`. -/
theorem barR_antitone_k (n N m k : ℕ) :
    barR n (N + m) N 0 (k + 1) ≤ barR n (N + m) N 0 k := by
  rw [barR_symm n (N + m) N 0 (k + 1), barR_symm n (N + m) N 0 k]
  exact barR_antitone_h n N m k

/-! ## Target 2: the mixed second difference

Only the middle binomial couples `h` and `k`, and its mixed second difference
is the ratio `(2N+h+k+2)/(2N+h+k+1)`.  Everything below stays multiplicative
until the very last step. -/

/-- **The mixed second difference of `Rbar`, exact form.**  All four
prefix/suffix binomials cancel, and what is left is
`Rbar(h+1,k+1)·Rbar(h,k) / (Rbar(h+1,k)·Rbar(h,k+1)) = (2N+h+k+2)/(2N+h+k+1)`,
here in cleared-denominator form. -/
theorem barR_mixed_identity (n q N h k : ℕ) :
    barR n q N (h + 1) (k + 1) * barR n q N h k * ((2 * N + h + k : ℕ) + 1 : ℚ)
      = barR n q N (h + 1) k * barR n q N h (k + 1)
          * ((2 * N + h + k : ℕ) + 2 : ℚ) := by
  have i1 : 2 * N + (h + 1) + (k + 1) = 2 * N + h + k + 2 := by omega
  have i2 : N + (k + 1) = N + k + 1 := by omega
  have i3 : 2 * N + (h + 1) + k = 2 * N + h + k + 1 := by omega
  have i4 : 2 * N + h + (k + 1) = 2 * N + h + k + 1 := by omega
  have keyN := mixed_difference_identity (2 * N + h + k) (N + k)
  have key : (((2 * N + h + k + 2).choose (N + k + 1) : ℚ)
      * ((2 * N + h + k).choose (N + k) : ℚ) * ((2 * N + h + k : ℕ) + 1 : ℚ))
      = ((2 * N + h + k + 1).choose (N + k + 1) : ℚ)
        * ((2 * N + h + k + 1).choose (N + k) : ℚ)
        * ((2 * N + h + k : ℕ) + 2 : ℚ) := by exact_mod_cast keyN
  have hP : (((2 * q + h).choose q : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((2 * q + h).choose q : ℚ) := by exact_mod_cast choose_pos_aux q h
    exact ne_of_gt this
  have hPk : (((2 * q + k).choose q : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((2 * q + k).choose q : ℚ) := by exact_mod_cast choose_pos_aux q k
    exact ne_of_gt this
  have hP1 : (((2 * q + (h + 1)).choose q : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((2 * q + (h + 1)).choose q : ℚ) := by
      exact_mod_cast choose_pos_aux q (h + 1)
    exact ne_of_gt this
  have hPk1 : (((2 * q + (k + 1)).choose q : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((2 * q + (k + 1)).choose q : ℚ) := by
      exact_mod_cast choose_pos_aux q (k + 1)
    exact ne_of_gt this
  rw [barR, barR, barR, barR, i1, i2, i3, i4,
    div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (by exact mul_ne_zero (mul_ne_zero hP1 hPk1) (mul_ne_zero hP hPk))
      (by exact mul_ne_zero (mul_ne_zero hP1 hPk) (mul_ne_zero hP hPk1))]
  linear_combination (((2 * n).choose n : ℚ) * ((2 * n).choose n : ℚ)
    * ((2 * q + h).choose q : ℚ) * ((2 * q + k).choose q : ℚ)
    * ((2 * q + (h + 1)).choose q : ℚ) * ((2 * q + (k + 1)).choose q : ℚ)) * key

/-- `F(h,k) = log Rbar(h,k)`, the quantity of paper Lemma `lem:corr`. -/
noncomputable def F (n q N h k : ℕ) : ℝ := Real.log ((barR n q N h k : ℚ) : ℝ)

lemma barR_real_pos (n q N h k : ℕ) : (0 : ℝ) < ((barR n q N h k : ℚ) : ℝ) := by
  exact_mod_cast barR_pos n q N h k

/-- **The mixed second difference bound** (proof of Lemma `lem:corr`):
`Δ_h Δ_k F = log(1 + 1/(2N+h+k+1)) ≤ 1/(2N+1)`. -/
theorem F_mixed_le (n q N h k : ℕ) :
    F n q N (h + 1) (k + 1) + F n q N h k
      ≤ F n q N (h + 1) k + F n q N h (k + 1) + 1 / (2 * (N : ℝ) + 1) := by
  set A := ((barR n q N (h + 1) (k + 1) : ℚ) : ℝ) with hAdef
  set B := ((barR n q N h k : ℚ) : ℝ) with hBdef
  set C := ((barR n q N (h + 1) k : ℚ) : ℝ) with hCdef
  set D := ((barR n q N h (k + 1) : ℚ) : ℝ) with hDdef
  have hA : (0 : ℝ) < A := barR_real_pos _ _ _ _ _
  have hB : (0 : ℝ) < B := barR_real_pos _ _ _ _ _
  have hC : (0 : ℝ) < C := barR_real_pos _ _ _ _ _
  have hD : (0 : ℝ) < D := barR_real_pos _ _ _ _ _
  have hid : A * B * (2 * (N : ℝ) + h + k + 1) = C * D * (2 * (N : ℝ) + h + k + 2) := by
    have := barR_mixed_identity n q N h k
    have h2 : ((barR n q N (h + 1) (k + 1) * barR n q N h k
        * ((2 * N + h + k : ℕ) + 1 : ℚ) : ℚ) : ℝ)
        = ((barR n q N (h + 1) k * barR n q N h (k + 1)
        * ((2 * N + h + k : ℕ) + 2 : ℚ) : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    rw [hAdef, hBdef, hCdef, hDdef]
    linarith [h2]
  have hM1 : (0 : ℝ) < 2 * (N : ℝ) + h + k + 1 := by positivity
  have hr : A * B = C * D * ((2 * (N : ℝ) + h + k + 2) / (2 * (N : ℝ) + h + k + 1)) := by
    field_simp
    linear_combination hid
  have hrpos : (0 : ℝ) < (2 * (N : ℝ) + h + k + 2) / (2 * (N : ℝ) + h + k + 1) := by
    apply div_pos (by positivity) hM1
  have hlog : Real.log A + Real.log B
      = Real.log C + Real.log D
        + Real.log ((2 * (N : ℝ) + h + k + 2) / (2 * (N : ℝ) + h + k + 1)) := by
    rw [← Real.log_mul (ne_of_gt hA) (ne_of_gt hB), hr,
      Real.log_mul (ne_of_gt (mul_pos hC hD)) (ne_of_gt hrpos),
      Real.log_mul (ne_of_gt hC) (ne_of_gt hD)]
  have hstep : Real.log ((2 * (N : ℝ) + h + k + 2) / (2 * (N : ℝ) + h + k + 1))
      ≤ 1 / (2 * (N : ℝ) + 1) := by
    have h1 := Real.log_le_sub_one_of_pos hrpos
    have h2 : (2 * (N : ℝ) + h + k + 2) / (2 * (N : ℝ) + h + k + 1) - 1
        = 1 / (2 * (N : ℝ) + h + k + 1) := by field_simp; ring
    have h3 : (1 : ℝ) / (2 * (N : ℝ) + h + k + 1) ≤ 1 / (2 * (N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ (h : ℝ) + k := by positivity
      linarith
    linarith [h1, h2 ▸ h1, h3]
  simp only [F, ← hAdef, ← hBdef, ← hCdef, ← hDdef]
  linarith [hlog, hstep]

/-- Logarithmic form of the boundary monotonicity: `Δ_h F(h,0) ≤ 0`. -/
theorem F_antitone_h (n N m h : ℕ) :
    F n (N + m) N (h + 1) 0 ≤ F n (N + m) N h 0 := by
  refine Real.log_le_log (barR_real_pos _ _ _ _ _) ?_
  exact_mod_cast barR_antitone_h n N m h

/-- Logarithmic form of the boundary monotonicity: `Δ_k F(0,k) ≤ 0`. -/
theorem F_antitone_k (n N m k : ℕ) :
    F n (N + m) N 0 (k + 1) ≤ F n (N + m) N 0 k := by
  refine Real.log_le_log (barR_real_pos _ _ _ _ _) ?_
  exact_mod_cast barR_antitone_k n N m k

/-! ## The summation over the rectangle

A purely real-analytic lemma: a function on `ℕ × ℕ` whose mixed second
difference is at most `c` and whose two boundary differences are `≤ 0`
satisfies `G h k ≤ G 0 0 + h·k·c`.  This is the "summing the mixed differences
over the rectangle `[0,h) × [0,k)`" step of paper Lemma `lem:corr`. -/

/-- First step: the `k`-forward difference of `G` at `h` is at most `h·c`. -/
lemma kdiff_le {G : ℕ → ℕ → ℝ} {c : ℝ}
    (hmix : ∀ h k, G (h + 1) (k + 1) + G h k ≤ G (h + 1) k + G h (k + 1) + c)
    (hb2 : ∀ k, G 0 (k + 1) ≤ G 0 k) :
    ∀ h k, G h (k + 1) - G h k ≤ (h : ℝ) * c := by
  intro h
  induction h with
  | zero => intro k; simpa using sub_nonpos.mpr (hb2 k)
  | succ h ih =>
      intro k
      have h1 := hmix h k
      have h2 := ih k
      push_cast
      linarith

/-- Second step: `G` decreases along the `h`-axis. -/
lemma boundary_le {G : ℕ → ℕ → ℝ} (hb1 : ∀ h, G (h + 1) 0 ≤ G h 0) :
    ∀ h, G h 0 ≤ G 0 0 := by
  intro h
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact le_trans (hb1 h) ih

/-- **The rectangle summation.**  Mixed second difference `≤ c` plus the two
boundary monotonicities give `G h k ≤ G 0 0 + h·k·c`. -/
theorem rect_sum_le {G : ℕ → ℕ → ℝ} {c : ℝ}
    (hmix : ∀ h k, G (h + 1) (k + 1) + G h k ≤ G (h + 1) k + G h (k + 1) + c)
    (hb1 : ∀ h, G (h + 1) 0 ≤ G h 0) (hb2 : ∀ k, G 0 (k + 1) ≤ G 0 k) :
    ∀ h k, G h k ≤ G 0 0 + (h : ℝ) * (k : ℝ) * c := by
  have hD := kdiff_le hmix hb2
  have hB := boundary_le hb1
  intro h k
  induction k with
  | zero => simpa using hB h
  | succ k ih =>
      have h1 := hD h k
      push_cast
      push_cast at ih
      nlinarith [h1, ih]

/-! ## Target 4: the corner `Rbar(0,0)`

`Rbar(0,0) = C(2n,n)·C(2N,N)/C(2q,q)²` with `n + N = 2q`.  The two-sided
central-binomial estimate `4^r/(2r) ≤ C(2r,r) ≤ 4^r` gives the clean absolute
bound `Rbar(0,0) ≤ (2q)²`.  This polynomial bound is all that the final
`C·log(e n)` in eq. `eq:Rfinal` needs.  The paper's sharper `O(1)`, from
`C(2r,r) ≍ 4^r/√r`, is proved in `CorrExact.lean` (`corrbound`, with
`C = log 3`). -/

/-- The central-binomial estimate at the corner, in ℕ. -/
theorem corner_nat (n N q : ℕ) (hq : 1 ≤ q) (hsum : n + N = 2 * q) :
    (2 * n).choose n * (2 * N).choose N
      ≤ (2 * q) ^ 2 * ((2 * q).choose q * (2 * q).choose q) := by
  have h1 : (2 * n).choose n ≤ 4 ^ n := by
    have := Nat.centralBinom_le_four_pow n
    rwa [Nat.centralBinom_eq_two_mul_choose] at this
  have h2 : (2 * N).choose N ≤ 4 ^ N := by
    have := Nat.centralBinom_le_four_pow N
    rwa [Nat.centralBinom_eq_two_mul_choose] at this
  have h3 : 4 ^ q ≤ 2 * q * ((2 * q).choose q) := by
    have := Nat.four_pow_le_two_mul_self_mul_centralBinom q hq
    rwa [Nat.centralBinom_eq_two_mul_choose] at this
  calc (2 * n).choose n * (2 * N).choose N ≤ 4 ^ n * 4 ^ N := Nat.mul_le_mul h1 h2
    _ = 4 ^ q * 4 ^ q := by rw [← pow_add, hsum, two_mul, pow_add]
    _ ≤ (2 * q * ((2 * q).choose q)) * (2 * q * ((2 * q).choose q)) :=
        Nat.mul_le_mul h3 h3
    _ = (2 * q) ^ 2 * ((2 * q).choose q * (2 * q).choose q) := by ring

/-- `Rbar(0,0) ≤ (2q)²`. -/
theorem barR_corner_le (n N q : ℕ) (hq : 1 ≤ q) (hsum : n + N = 2 * q) :
    barR n q N 0 0 ≤ ((2 * q : ℕ) : ℚ) ^ 2 := by
  have hden : (0 : ℚ) < ((2 * q + 0).choose q : ℚ) * ((2 * q + 0).choose q : ℚ) := by
    have : (0 : ℚ) < ((2 * q + 0).choose q : ℚ) := by exact_mod_cast choose_pos_aux q 0
    exact mul_pos this this
  rw [barR, div_le_iff₀ hden]
  have hkey := corner_nat n N q hq hsum
  have hcast : (((2 * n).choose n * (2 * N).choose N : ℕ) : ℚ)
      ≤ (((2 * q) ^ 2 * ((2 * q).choose q * (2 * q).choose q) : ℕ) : ℚ) := by
    exact_mod_cast hkey
  push_cast at hcast
  have e1 : 2 * N + 0 + 0 = 2 * N := by omega
  have e2 : N + 0 = N := by omega
  have e3 : 2 * q + 0 = 2 * q := by omega
  rw [e1, e2, e3]
  push_cast
  linarith [hcast]

/-- `F(0,0) ≤ 2·log(2q)`. -/
theorem F_corner_le (n N q : ℕ) (hq : 1 ≤ q) (hsum : n + N = 2 * q) :
    F n q N 0 0 ≤ 2 * Real.log (2 * (q : ℝ)) := by
  have h1 : ((barR n q N 0 0 : ℚ) : ℝ) ≤ (2 * (q : ℝ)) ^ 2 := by
    have := barR_corner_le n N q hq hsum
    have h2 : ((barR n q N 0 0 : ℚ) : ℝ) ≤ ((((2 * q : ℕ) : ℚ) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at h2
    linarith
  have hpos : (0 : ℝ) < 2 * (q : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  calc F n q N 0 0 ≤ Real.log ((2 * (q : ℝ)) ^ 2) :=
        Real.log_le_log (barR_real_pos _ _ _ _ _) h1
    _ = 2 * Real.log (2 * (q : ℝ)) := by
        rw [Real.log_pow]; push_cast; ring

/-! ## Strict positivity of the bridge count

Needed to take logarithms of `R(x,y)`.  There is always at least one
nonnegative path when `b ≤ a + h`: do all the up-steps first. -/

private theorem pathCount_pos_aux : ∀ (L a b h : ℕ), a + b ≤ L → b ≤ a + h →
    0 < pathCount a b h := by
  intro L
  induction L with
  | zero =>
      intro a b h hL _
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp
  | succ L ih =>
      intro a b h hL hab
      match b with
      | 0 => rw [pathCount_bzero]; omega
      | (b + 1) =>
        match a with
        | 0 => rw [pathCount_azero (b + 1) h (by omega)]; omega
        | (a + 1) =>
          match h with
          | 0 =>
              rw [pathCount_up_hzero]
              exact ih a (b + 1) 1 (by omega) (by omega)
          | (h + 1) =>
              rw [pathCount_split]
              have := ih (a + 1) b h (by omega) (by omega)
              omega

/-- There is always a nonnegative path when `b ≤ a + h`. -/
theorem pathCount_pos (a b h : ℕ) (hab : b ≤ a + h) : 0 < pathCount a b h :=
  pathCount_pos_aux (a + b) a b h le_rfl hab

/-- The bridge count is always strictly positive. -/
theorem bridge_pos (N h k : ℕ) : 0 < bridge N h k := by
  rw [bridge]; exact pathCount_pos _ _ _ (by omega)

lemma piXY_pos (n N h k : ℕ) : 0 < piXY n N h k := by
  have h1 : (0 : ℚ) < (bridge N h k : ℚ) := by exact_mod_cast bridge_pos N h k
  have h2 : (0 : ℚ) < (catalan n : ℚ) := by exact_mod_cast catalan_pos' n
  exact div_pos h1 h2

lemma Rratio_pos (n q N h k : ℕ) : 0 < Rratio n q N h k :=
  div_pos (piXY_pos n N h k) (mul_pos (piX_pos n q h) (piX_pos n q k))

/-! ## Target 5: assembly -/

/-- Summing the mixed differences over the rectangle: `F(h,k) ≤ F(0,0) + hk/(2N+1)`. -/
theorem F_le_corner (n N m h k : ℕ) :
    F n (N + m) N h k
      ≤ F n (N + m) N 0 0 + (h : ℝ) * (k : ℝ) * (1 / (2 * (N : ℝ) + 1)) :=
  rect_sum_le (G := fun a b => F n (N + m) N a b)
    (fun a b => F_mixed_le n (N + m) N a b)
    (fun a => F_antitone_h n N m a) (fun b => F_antitone_k n N m b) h k

/-- **Paper Lemma `lem:corr`** (balanced two-end correlation) with the corner
constant `2·log(2q)`: `log Rbar(h,k) ≤ 2·log(2q) + hk/(2N+1)` with `q = N+m`,
`n = N+2m`.  The paper's form, with an absolute constant, is `corrbound`
(`CorrExact.lean`). -/
theorem log_barR_le (n N m h k : ℕ) (hq : 1 ≤ N + m) (hn : n = N + 2 * m) :
    F n (N + m) N h k
      ≤ 2 * Real.log (2 * ((N : ℝ) + m)) + (h : ℝ) * (k : ℝ) / (2 * (N : ℝ) + 1) := by
  have hcorner := F_corner_le n N (N + m) hq (by omega)
  have hcast : ((((N + m : ℕ)) : ℝ)) = (N : ℝ) + m := by push_cast; ring
  rw [hcast] at hcorner
  have hrect := F_le_corner n N m h k
  have : (h : ℝ) * (k : ℝ) * (1 / (2 * (N : ℝ) + 1))
      = (h : ℝ) * (k : ℝ) / (2 * (N : ℝ) + 1) := by ring
  linarith [hrect, hcorner, this ▸ hrect]

/-- The `2hk ≤ h² + k²` and `2(2N+1) ≥ 3n` step of paper eq. `eq:Rfinal`. -/
lemma hk_bound (n N h k : ℕ) (hn1 : 1 ≤ n) (hN : 3 * n ≤ 4 * N) :
    (h : ℝ) * (k : ℝ) / (2 * (N : ℝ) + 1) ≤ ((h : ℝ) ^ 2 + (k : ℝ) ^ 2) / (3 * n) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hNR : 3 * (n : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hN
  have hd1 : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < 3 * (n : ℝ) := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hsq : 2 * ((h : ℝ) * (k : ℝ)) ≤ (h : ℝ) ^ 2 + (k : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((h : ℝ) - (k : ℝ))]
  have hhk : (0 : ℝ) ≤ (h : ℝ) * (k : ℝ) := by positivity
  nlinarith [hsq, hhk, hNR, hd1]

/-- `log(n+1) + 2·log(2q) ≤ 3·log(e·n)` for `1 ≤ n` and `q ≤ n`. -/
lemma const_bound (n q : ℕ) (hn1 : 1 ≤ n) (hqn : q ≤ n) :
    Real.log ((n : ℝ) + 1) + 2 * Real.log (2 * (q : ℝ))
      ≤ 3 * Real.log (Real.exp 1 * (n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hqR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have e1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have e2 : Real.log (2 * (q : ℝ)) ≤ Real.log (2 * (n : ℝ)) := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · subst hq0
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · have : (0 : ℝ) < 2 * (q : ℝ) := by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
        linarith
      exact Real.log_le_log this (by linarith)
  have e3 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) (by linarith)
  have e4 : Real.log (Real.exp 1 * (n : ℝ)) = 1 + Real.log (n : ℝ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (by linarith), Real.log_exp]
  have e5 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  rw [e4]
  linarith [e1, e2, e3, e5]

/-- **Paper eq. `eq:Rfinal`**, the boxed two-end correlation bound:
`log R(x,y) ≤ 3·log(e n) + (h² + k²)/(3n)`, under the relations of `eq:qN`
`n = N + 2m`, `q = N + m` and `N ≥ 3n/4`. -/
theorem log_Rratio_le (n N m h k : ℕ) (hn : n = N + 2 * m) (hN : 3 * n ≤ 4 * N)
    (hn1 : 1 ≤ n) :
    Real.log ((Rratio n (N + m) N h k : ℚ) : ℝ)
      ≤ 3 * Real.log (Real.exp 1 * (n : ℝ))
        + ((h : ℝ) ^ 2 + (k : ℝ) ^ 2) / (3 * (n : ℝ)) := by
  have hqn : N + m ≤ n := by omega
  have hq1 : 1 ≤ N + m := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hRpos : (0 : ℝ) < ((Rratio n (N + m) N h k : ℚ) : ℝ) := by
    exact_mod_cast Rratio_pos n (N + m) N h k
  have hbpos : (0 : ℝ) < ((barR n (N + m) N h k : ℚ) : ℝ) := barR_real_pos _ _ _ _ _
  have hRle : ((Rratio n (N + m) N h k : ℚ) : ℝ)
      ≤ ((n : ℝ) + 1) * ((barR n (N + m) N h k : ℚ) : ℝ) := by
    have := Rratio_le n (N + m) N h k hqn
    have h2 : ((Rratio n (N + m) N h k : ℚ) : ℝ)
        ≤ ((((n : ℚ) + 1) * barR n (N + m) N h k : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  have hstep1 : Real.log ((Rratio n (N + m) N h k : ℚ) : ℝ)
      ≤ Real.log ((n : ℝ) + 1) + F n (N + m) N h k := by
    have := Real.log_le_log hRpos hRle
    rwa [Real.log_mul (ne_of_gt hnpos) (ne_of_gt hbpos), ← F] at this
  have hstep2 := log_barR_le n N m h k hq1 hn
  have hcast : ((((N + m : ℕ)) : ℝ)) = (N : ℝ) + m := by push_cast; ring
  have hstep3 := const_bound n (N + m) hn1 hqn
  rw [hcast] at hstep3
  have hstep4 := hk_bound n N h k hn1 hN
  linarith [hstep1, hstep2, hstep3, hstep4]

/-! ### Numerical sanity checks (kernel-verified `example`s) -/

/-- `Rbar(0,0)` for `n = 2`, `q = 1`, `N = 0`:
`C(4,2)·C(0,0) / (C(2,1)·C(2,1)) = 6/4 = 3/2`. -/
example : barR 2 1 0 0 0 = 3 / 2 := by norm_num [barR, Nat.choose]

/-- `Rbar(1,0)` for `n = 2`, `q = 1`, `N = 0`:
`C(4,2)·C(1,0) / (C(3,1)·C(2,1)) = 6/6 = 1`, so indeed `Rbar(1,0) ≤ Rbar(0,0)`
as `barR_antitone_h` asserts (here with `N = 0`, `m = 1`). -/
example : barR 2 1 0 1 0 = 1 := by norm_num [barR, Nat.choose]

/-- The corner bound `Rbar(0,0) ≤ (2q)²` is far from tight at `n = 2`:
`3/2 ≤ 4`. -/
example : barR 2 1 0 0 0 ≤ ((2 * 1 : ℕ) : ℚ) ^ 2 := by norm_num [barR, Nat.choose]

end Correlation

end DyckCert
