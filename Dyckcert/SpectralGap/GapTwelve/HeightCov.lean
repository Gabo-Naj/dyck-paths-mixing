/-
Paper Appendix A (the `n/12` gap), §"The two ends carry different information",
eq. (height-cov): for ARBITRARY functions `u` of `X` (the prefix through the `m`-th
up-step) and `v` of `Y` (the suffix through the `m`-th down-step counted from the right),
with `a = 2m` and `b = 2n − a`,
  `E[u v] = E[ E[u | H_a] · E[v | H_b] ]`
under the uniform law on `D_n`.

`GapTwelve.markov_cut` (Splice.lean) is the one-cut Markov property; `endsCorrelation`
(TwoEnds.lean) uses the two-cut identity only for `u = E[f | X]`, `v = E[f | Y]` inside a
proof. Here it is a standalone theorem for arbitrary `u`, `v`.

Hypothesis: `2m ≤ n` (i.e. `a ≤ b`). It holds for the paper's `m = ⌊n/4⌋`
(`height_cov_quarter` has no hypothesis at all), and some such condition is needed: for
`m = n ≥ 1` the reveals `X`, `Y` are the whole word, while `H_a = H_{2n}` and `H_b = H_0`
are constant. The paper's `m > 0` is not needed (for `m = 0` both sides are `u·v`, constants).
-/
import Dyckcert.SpectralGap.GapTwelve.TwoEnds
namespace DyckCert
namespace GapTwelve

open Finset

variable {n : ℕ}

/-- The left reveal `X`: the prefix of `x` through its `m`-th up-step, as a list of
letters (`true = U`). -/
noncomputable def revealX (n m : ℕ) (x : DyckWordN n) : List Bool :=
  (List.ofFn x.1).take (TwoEnded.prefLen n m x.1)

/-- The right reveal `Y`: the suffix of `x` through its `m`-th down-step counted from
the right, as a list of letters. -/
noncomputable def revealY (n m : ℕ) (x : DyckWordN n) : List Bool :=
  (List.ofFn x.1).drop (2 * n - TwoEnded.prefLen n m (rcWord n x.1))

lemma revealX_eq_of_prefixKey {m : ℕ} (hm : m ≤ n) {x y : DyckWordN n}
    (h : prefixKey n m x = prefixKey n m y) : revealX n m x = revealX n m y := by
  have hL := Marginals.prefLen_eq_of_prefixKey_eq n m x y hm h
  have ht := (Marginals.prefixKey_eq_iff n m x y hm).mp h.symm
  unfold revealX
  rw [← hL]
  exact ht.symm

lemma revealY_eq_of_suffixKey {m : ℕ} (hm : m ≤ n) {x y : DyckWordN n}
    (h : suffixKey n m x = suffixKey n m y) : revealY n m x = revealY n m y := by
  have hL : TwoEnded.prefLen n m (rcWord n x.1) = TwoEnded.prefLen n m (rcWord n y.1) :=
    Marginals.prefLen_eq_of_prefixKey_eq n m (Marginals.rcDyck n x) (Marginals.rcDyck n y)
      hm h
  have ht := (Marginals.suffixKey_eq_iff n m x y hm).mp h.symm
  unfold revealY
  rw [← hL]
  exact ht.symm

/-- **eq. (height-cov), class form**: if `u` is constant on the atoms of `X`
(`prefixKey n m`) and `v` on the atoms of `Y` (`suffixKey n m`), then, with `a = 2m`,
`b = 2n − a` and `a ≤ b`, `∑ u v = ∑ E[u | H_a] E[v | H_b]`. -/
theorem height_cov_sum (m : ℕ) (hm : 2 * m ≤ n) (u v : DyckWordN n → ℝ)
    (hu : ∀ x y, prefixKey n m x = prefixKey n m y → u x = u y)
    (hv : ∀ x y, suffixKey n m x = suffixKey n m y → v x = v y) :
    ∑ x, u x * v x
      = ∑ x, condAvg n (hgt n (2 * m)) u x * condAvg n (hgt n (2 * n - 2 * m)) v x := by
  set a := 2 * m with ha_def
  set b := 2 * n - 2 * m with hb_def
  have hle : a ≤ b := by omega
  have hub : DependsBelow b u := fun x y h =>
    hu x y (prefixKey_dependsBelow m (by omega) x y fun i hi => h i (by omega))
  have hua : DependsBelow a u := fun x y h =>
    hu x y (prefixKey_dependsBelow m (by omega) x y h)
  have hvb : DependsAbove b v := fun x y _ h =>
    hv x y (suffixKey_dependsAbove m (by omega) x y h)
  set ψ : ℤ → ℝ := fun h => avgOn n (univ.filter fun x => hgt n b x = h) v with hψ
  have hψx : ∀ x, condAvg n (hgt n b) v x = ψ (hgt n b x) := fun x => rfl
  calc ∑ x, u x * v x = ∑ x, u x * condAvg n (hgt n b) v x := markov_cut b u v hub hvb
    _ = ∑ x, u x * ψ (hgt n b x) := by simp only [hψx]
    _ = ∑ x, u x * condAvg n (hgt n a) (fun y => ψ (hgt n b y)) x :=
        markov_cut a u (fun y => ψ (hgt n b y)) hua (hgt_dependsAbove hle ψ)
    _ = ∑ x, condAvg n (hgt n a) u x * ψ (hgt n b x) := sum_mul_condAvg_comm _ _ _
    _ = ∑ x, condAvg n (hgt n a) u x * condAvg n (hgt n b) v x := by simp only [hψx]

/-- **eq. (height-cov)**, exactly as in the paper: for ARBITRARY functions `U` of the
left reveal `X` and `V` of the right reveal `Y`, with `u = U(X)`, `v = V(Y)`, `a = 2m`
and `b = 2n − a` (`a ≤ b`), under the uniform law on `D_n`:
`E[u v] = E[ E[u | H_a] · E[v | H_b] ]`. -/
theorem height_cov (m : ℕ) (hm : 2 * m ≤ n) (U V : List Bool → ℝ) :
    avgOn n univ (fun x => U (revealX n m x) * V (revealY n m x))
      = avgOn n univ (fun x =>
          condAvg n (hgt n (2 * m)) (fun y => U (revealX n m y)) x *
            condAvg n (hgt n (2 * n - 2 * m)) (fun y => V (revealY n m y)) x) := by
  unfold avgOn
  rw [height_cov_sum m hm (fun y => U (revealX n m y)) (fun y => V (revealY n m y))
    (fun x y h => by rw [revealX_eq_of_prefixKey (by omega) h])
    (fun x y h => by rw [revealY_eq_of_suffixKey (by omega) h])]

/-- eq. (height-cov) for the paper's choice `m = ⌊n/4⌋`, with no hypothesis on `n`. -/
theorem height_cov_quarter (n : ℕ) (U V : List Bool → ℝ) :
    avgOn n univ (fun x => U (revealX n (n / 4) x) * V (revealY n (n / 4) x))
      = avgOn n univ (fun x =>
          condAvg n (hgt n (2 * (n / 4))) (fun y => U (revealX n (n / 4) y)) x *
            condAvg n (hgt n (2 * n - 2 * (n / 4))) (fun y => V (revealY n (n / 4) y)) x) :=
  height_cov (n / 4) (by omega) U V

end GapTwelve
end DyckCert
