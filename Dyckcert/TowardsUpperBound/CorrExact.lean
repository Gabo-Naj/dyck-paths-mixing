/-
Paper Lemma `lem:corr`, eq. `eq:corrbound`, with an **absolute** constant:
`log Rbar(h,k) ≤ C + hk/(2N+1)` (here `C = log 3`), under the relations of `eq:qN`
`n = N + 2m`, `q = N + m`, `N ≥ 3n/4`.

Route (as in the paper): `F(h,k) ≤ F(0,0) + hk/(2N+1)` is `F_le_corner`;
the corner `F(0,0) = log[C(2n,n) C(2N,N) / C(2q,q)²]` is bounded using the
two-sided central-binomial estimates
`16^r ≤ 4r·C(2r,r)²` (r ≥ 1) and `C(2r,r)²·(2r+1) ≤ 16^r`,
i.e. `1/(4r) ≤ (C(2r,r)/4^r)² ≤ 1/(2r+1)`.

The hypothesis `N ≥ 3n/4` cannot be dropped: for `N = 0` (`n = 2m`, `q = m`)
`Rbar(0,0) = C(4m,2m)/C(2m,m)²`, which grows like `√(πm/2)`.
-/
import Dyckcert.TowardsUpperBound.Correlation
namespace DyckCert

namespace Correlation

/-- Upper central-binomial estimate: `C(2r,r)²·(2r+1) ≤ 16^r`. -/
lemma centralBinom_sq_mul_le (r : ℕ) :
    r.centralBinom ^ 2 * (2 * r + 1) ≤ 16 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec := Nat.succ_mul_centralBinom_succ r
    -- multiply the goal by `(r+1)^2 > 0`
    have hpos : 0 < (r + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have e1 : (r + 1).centralBinom ^ 2 * (2 * (r + 1) + 1) * (r + 1) ^ 2
        = ((r + 1) * (r + 1).centralBinom) ^ 2 * (2 * r + 3) := by ring
    rw [e1, hrec]
    have e2 : (2 * (2 * r + 1) * r.centralBinom) ^ 2 * (2 * r + 3)
        = (r.centralBinom ^ 2 * (2 * r + 1)) * (4 * (2 * r + 1) * (2 * r + 3)) := by ring
    rw [e2, pow_succ]
    calc (r.centralBinom ^ 2 * (2 * r + 1)) * (4 * (2 * r + 1) * (2 * r + 3))
        ≤ 16 ^ r * (4 * (2 * r + 1) * (2 * r + 3)) := Nat.mul_le_mul_right _ ih
      _ ≤ 16 ^ r * (16 * (r + 1) ^ 2) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = 16 ^ r * 16 * (r + 1) ^ 2 := by ring

/-- Lower central-binomial estimate: `16^r ≤ 4r·C(2r,r)²` for `r ≥ 1`. -/
lemma sixteen_pow_le_centralBinom_sq (r : ℕ) (hr : 1 ≤ r) :
    16 ^ r ≤ 4 * r * r.centralBinom ^ 2 := by
  induction r, hr using Nat.le_induction with
  | base => simp [Nat.centralBinom, Nat.choose]
  | succ r hr ih =>
    have hrec := Nat.succ_mul_centralBinom_succ r
    have hpos : 0 < r * (r + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have e1 : 4 * (r + 1) * (r + 1).centralBinom ^ 2 * (r * (r + 1) ^ 2)
        = 4 * r * (r + 1) * ((r + 1) * (r + 1).centralBinom) ^ 2 := by ring
    rw [e1, hrec]
    have e2 : 4 * r * (r + 1) * (2 * (2 * r + 1) * r.centralBinom) ^ 2
        = (4 * r * r.centralBinom ^ 2) * (4 * (r + 1) * (2 * r + 1) ^ 2) := by ring
    rw [e2, pow_succ]
    calc 16 ^ r * 16 * (r * (r + 1) ^ 2)
        = 16 ^ r * (16 * r * (r + 1) ^ 2) := by ring
      _ ≤ 16 ^ r * (4 * (r + 1) * (2 * r + 1) ^ 2) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ ≤ (4 * r * r.centralBinom ^ 2) * (4 * (r + 1) * (2 * r + 1) ^ 2) :=
          Nat.mul_le_mul_right _ ih

/-- The corner estimate in ℕ: `C(2n,n)·C(2N,N) ≤ 3·C(2q,q)²` when
`n + N = 2q`, `N ≤ n` and `3n ≤ 4N`. -/
theorem corner_nat_abs (n N q : ℕ) (hsum : n + N = 2 * q) (hNn : N ≤ n)
    (hN : 3 * n ≤ 4 * N) :
    n.centralBinom * N.centralBinom ≤ 3 * (q.centralBinom * q.centralBinom) := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · have hn0 : n = 0 := by omega
    have hN0 : N = 0 := by omega
    subst hn0; subst hN0; subst hq0; simp
  have hU1 := centralBinom_sq_mul_le n
  have hU2 := centralBinom_sq_mul_le N
  have hL := sixteen_pow_le_centralBinom_sq q hq1
  -- `(2n+1)(2N+1)·(C_n C_N)² ≤ 16^(n+N) = 16^q·16^q ≤ (4q)²·(C_q²)²`
  have hchain : (n.centralBinom * N.centralBinom) ^ 2 * ((2 * n + 1) * (2 * N + 1))
      ≤ (4 * q) ^ 2 * (q.centralBinom * q.centralBinom) ^ 2 := by
    calc (n.centralBinom * N.centralBinom) ^ 2 * ((2 * n + 1) * (2 * N + 1))
        = (n.centralBinom ^ 2 * (2 * n + 1)) * (N.centralBinom ^ 2 * (2 * N + 1)) := by
          ring
      _ ≤ 16 ^ n * 16 ^ N := Nat.mul_le_mul hU1 hU2
      _ = 16 ^ q * 16 ^ q := by rw [← pow_add, hsum, two_mul, pow_add]
      _ ≤ (4 * q * q.centralBinom ^ 2) * (4 * q * q.centralBinom ^ 2) :=
          Nat.mul_le_mul hL hL
      _ = (4 * q) ^ 2 * (q.centralBinom * q.centralBinom) ^ 2 := by ring
  have hpoly : 16 * q ^ 2 ≤ 9 * ((2 * n + 1) * (2 * N + 1)) := by nlinarith
  have hsq : (n.centralBinom * N.centralBinom) ^ 2
      ≤ (3 * (q.centralBinom * q.centralBinom)) ^ 2 := by
    have hpos : 0 < (2 * n + 1) * (2 * N + 1) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc (n.centralBinom * N.centralBinom) ^ 2 * ((2 * n + 1) * (2 * N + 1))
        ≤ (4 * q) ^ 2 * (q.centralBinom * q.centralBinom) ^ 2 := hchain
      _ = (16 * q ^ 2) * (q.centralBinom * q.centralBinom) ^ 2 := by ring
      _ ≤ (9 * ((2 * n + 1) * (2 * N + 1))) * (q.centralBinom * q.centralBinom) ^ 2 :=
          Nat.mul_le_mul_right _ hpoly
      _ = (3 * (q.centralBinom * q.centralBinom)) ^ 2 * ((2 * n + 1) * (2 * N + 1)) := by
          ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp hsq

/-- `Rbar(0,0) ≤ 3` under `n + N = 2q`, `N ≤ n`, `3n ≤ 4N`. -/
theorem barR_corner_le_three (n N q : ℕ) (hsum : n + N = 2 * q) (hNn : N ≤ n)
    (hN : 3 * n ≤ 4 * N) : barR n q N 0 0 ≤ 3 := by
  have hden : (0 : ℚ) < ((2 * q + 0).choose q : ℚ) * ((2 * q + 0).choose q : ℚ) := by
    have : (0 : ℚ) < ((2 * q + 0).choose q : ℚ) := by exact_mod_cast choose_pos_aux q 0
    exact mul_pos this this
  rw [barR, div_le_iff₀ hden]
  have hkey := corner_nat_abs n N q hsum hNn hN
  simp only [Nat.centralBinom_eq_two_mul_choose] at hkey
  have hcast : (((2 * n).choose n * (2 * N).choose N : ℕ) : ℚ)
      ≤ ((3 * ((2 * q).choose q * (2 * q).choose q) : ℕ) : ℚ) := by
    exact_mod_cast hkey
  push_cast at hcast
  have e1 : 2 * N + 0 + 0 = 2 * N := by omega
  have e2 : N + 0 = N := by omega
  have e3 : 2 * q + 0 = 2 * q := by omega
  rw [e1, e2, e3]
  linarith [hcast]

/-- The corner: `log Rbar(0,0) ≤ log 3` under the relations of `eq:qN`. -/
theorem F_corner_le_log_three (n N m : ℕ) (hn : n = N + 2 * m) (hN : 3 * n ≤ 4 * N) :
    F n (N + m) N 0 0 ≤ Real.log 3 := by
  have h3 := barR_corner_le_three n N (N + m) (by omega) (by omega) hN
  have h1 : ((barR n (N + m) N 0 0 : ℚ) : ℝ) ≤ 3 := by exact_mod_cast h3
  exact Real.log_le_log (barR_real_pos _ _ _ _ _) h1

/-- **Paper Lemma `lem:corr`, eq. `eq:corrbound`**, with the explicit absolute
constant `C = log 3`: `log Rbar(h,k) ≤ log 3 + hk/(2N+1)`, for `q = N + m`,
`n = N + 2m`, `N ≥ 3n/4`. -/
theorem log_barR_le_log_three (n N m h k : ℕ) (hn : n = N + 2 * m) (hN : 3 * n ≤ 4 * N) :
    Real.log ((barR n (N + m) N h k : ℚ) : ℝ)
      ≤ Real.log 3 + (h : ℝ) * (k : ℝ) / (2 * (N : ℝ) + 1) := by
  have hcorner := F_corner_le_log_three n N m hn hN
  have hrect := F_le_corner n N m h k
  have e : (h : ℝ) * (k : ℝ) * (1 / (2 * (N : ℝ) + 1))
      = (h : ℝ) * (k : ℝ) / (2 * (N : ℝ) + 1) := by ring
  rw [e] at hrect
  change F n (N + m) N h k ≤ _
  linarith

/-- **Paper Lemma `lem:corr`, eq. `eq:corrbound`** exactly as stated: there is an
absolute constant `C` (independent of `n, N, m, h, k`) with
`log Rbar(h,k) ≤ C + hk/(2N+1)`, under the relations of `eq:qN`, `q = N + m`,
`n = N + 2m` and `N ≥ 3n/4` (the latter is used in the paper's proof and is
necessary, see the module docstring). -/
theorem corrbound :
    ∃ C : ℝ, ∀ n N m h k : ℕ, n = N + 2 * m → 3 * n ≤ 4 * N →
      Real.log ((barR n (N + m) N h k : ℚ) : ℝ)
        ≤ C + (h : ℝ) * (k : ℝ) / (2 * (N : ℝ) + 1) :=
  ⟨Real.log 3, fun n N m h k hn hN => log_barR_le_log_three n N m h k hn hN⟩

/-- `m·C(2m,m)⁴ ≤ 2·C(4m,2m)²`: at `N = 0` the corner `Rbar(0,0)` is at
least `√(m/2)`. -/
lemma corner_lower_N_zero (m : ℕ) :
    m * m.centralBinom ^ 4 ≤ 2 * (2 * m).centralBinom ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp
  have hL := sixteen_pow_le_centralBinom_sq (2 * m) (by omega)
  have hU := centralBinom_sq_mul_le m
  have hU2 : (m.centralBinom ^ 2 * (2 * m + 1)) ^ 2 ≤ (16 ^ m) ^ 2 :=
    Nat.pow_le_pow_left hU 2
  have e : (16 ^ m) ^ 2 = 16 ^ (2 * m) := by rw [← pow_mul, mul_comm]
  rw [e] at hU2
  have hchain : m.centralBinom ^ 4 * (2 * m + 1) ^ 2
      ≤ 4 * (2 * m) * (2 * m).centralBinom ^ 2 := by
    calc m.centralBinom ^ 4 * (2 * m + 1) ^ 2
        = (m.centralBinom ^ 2 * (2 * m + 1)) ^ 2 := by ring
      _ ≤ _ := hU2.trans hL
  have hpos : 0 < 4 * m := by omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc m * m.centralBinom ^ 4 * (4 * m) = m.centralBinom ^ 4 * (4 * m ^ 2) := by ring
    _ ≤ m.centralBinom ^ 4 * (2 * m + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ 4 * (2 * m) * (2 * m).centralBinom ^ 2 := hchain
    _ = 2 * (2 * m).centralBinom ^ 2 * (4 * m) := by ring

/-- **The hypothesis `N ≥ 3n/4` in `corrbound` cannot be dropped**: under
only the relations `n = N + 2m`, `q = N + m` there is no absolute constant,
since at `N = 0`, `h = k = 0` one has `Rbar(0,0)² ≥ m/2`. -/
theorem corrbound_fails_without_N_large :
    ¬ ∃ C : ℝ, ∀ N m h k : ℕ,
      Real.log ((barR (N + 2 * m) (N + m) N h k : ℚ) : ℝ)
        ≤ C + (h : ℝ) * (k : ℝ) / (2 * (N : ℝ) + 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.exp C ^ 2)
  have h1 := hC 0 m 0 0
  simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, zero_add] at h1
  set b : ℝ := ((barR (2 * m) m 0 0 0 : ℚ) : ℝ) with hb
  have hbpos : 0 < b := barR_real_pos _ _ _ _ _
  have hble : b ≤ Real.exp C := by
    rw [← Real.exp_log hbpos]; exact Real.exp_le_exp.mpr h1
  have hbeq : b * ((m.centralBinom : ℝ) ^ 2) = ((2 * m).centralBinom : ℝ) := by
    have hc : (0 : ℝ) < ((2 * m).choose m : ℝ) := by exact_mod_cast centralBinom_pos' m
    rw [hb, barR]
    simp only [Nat.centralBinom_eq_two_mul_choose]
    push_cast
    simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one]
    field_simp
  have hcpos : (0 : ℝ) < (m.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have hlow : (m : ℝ) * (m.centralBinom : ℝ) ^ 4 ≤ 2 * ((2 * m).centralBinom : ℝ) ^ 2 := by
    exact_mod_cast corner_lower_N_zero m
  rw [← hbeq] at hlow
  have hc4 : (0 : ℝ) < (m.centralBinom : ℝ) ^ 4 := by positivity
  have hmb : (m : ℝ) ≤ 2 * b ^ 2 := by
    have : (m : ℝ) * (m.centralBinom : ℝ) ^ 4 ≤ (2 * b ^ 2) * (m.centralBinom : ℝ) ^ 4 := by
      nlinarith [hlow]
    exact le_of_mul_le_mul_right this hc4
  have hb2 : b ^ 2 ≤ Real.exp C ^ 2 := pow_le_pow_left₀ hbpos.le hble 2
  linarith

end Correlation

end DyckCert
