import Dyckcert.UpperBound.SectionTwelve
import Dyckcert.SpectralGap.SectorDecomposition

/-!
# The Laplacian `L_n`: paper eqs. `(eq:PL)` and `(eq:edgeform)`

Conventions (paper §`sec:intro`, "Setup"):
* `L_n` is the unnormalised graph Laplacian of the transposition graph,
  `(L_n f)(x) = ∑_{y ∼ x} (f x − f y)`; in Lean this is `SectorDec.lap n f x
  = ∑ y, if Adj n x y then f x − f y else 0`, where `Adj n x y` means `x ≠ y` and `y` is
  obtained from `x` by one legal transposition.
* `P n x y` is the transition matrix of the chain `P_n` (rational entries, cast to `ℝ`), and
  `numPairs n = N_n = n(2n−1)`.
* `π` is uniform on `D_n`, `M = |D_n| = Fintype.card (DyckWordN n)`, and
  `⟨g, h⟩_π = (1/M) ∑_x g x · h x` (`piInner`).
* The edges `{x,y}` of the transposition graph are the elements of the `edgeFinset` of the
  simple graph `dyckGraph n` (unordered pairs, each counted once).
-/

namespace DyckCert
namespace Laplacian

open Finset

/-! ## `(eq:PL)`: `I − P_n = L_n / N_n` -/

/-- **Paper eq. `(eq:PL)`, operator form.** For `n ≥ 1`, every `f : D_n → ℝ` and every
`x ∈ D_n`: `((I − P_n) f)(x) = (L_n f)(x) / N_n`. (For `n = 0` the identity fails trivially:
`N_0 = 0`.) -/
theorem eq_PL (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    f x - ∑ y, (P n x y : ℝ) * f y = SectorDec.lap n f x / (numPairs n : ℝ) := by
  have h1 : f x - ∑ y, (P n x y : ℝ) * f y = ∑ y, (P n x y : ℝ) * (f x - f y) := by
    have := sum_P_eq_one n hn x
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, this, one_mul]
  rw [h1, SectorDec.lap, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    have hadj : ¬ Adj n x x := fun h => h.1 rfl
    simp [hadj]
  · rw [SectionTwelve.P_eq_of_ne n hxy]
    by_cases hadj : Adj n x y <;> simp [hadj]; ring

/-- The matrix of `L_n`: `L_n(x,y) = deg(x)·[x = y] − [x ∼ y]`, with
`deg(x) = #{y : y ∼ x}`. -/
noncomputable def lapMat (n : ℕ) (x y : DyckWordN n) : ℝ :=
  (if x = y then ((univ.filter fun z => Adj n x z).card : ℝ) else 0) -
    (if Adj n x y then 1 else 0)

/-- `lapMat` is the matrix of `SectorDec.lap`: `(L_n f)(x) = ∑_y L_n(x,y) f(y)`. -/
theorem lap_eq_sum_lapMat (n : ℕ) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    SectorDec.lap n f x = ∑ y, lapMat n x y * f y := by
  unfold SectorDec.lap lapMat
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_filter]

/-- **Paper eq. `(eq:PL)`, matrix form.** For `n ≥ 1`, entrywise
`I(x,y) − P_n(x,y) = L_n(x,y) / N_n`. -/
theorem eq_PL_matrix (n : ℕ) (hn : 1 ≤ n) (x y : DyckWordN n) :
    (if x = y then (1 : ℝ) else 0) - (P n x y : ℝ) = lapMat n x y / (numPairs n : ℝ) := by
  have h := eq_PL n hn (fun z => if z = y then (1 : ℝ) else 0) x
  rw [lap_eq_sum_lapMat] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h

/-! ## `(eq:edgeform)`: `⟨f, L_n log f⟩_π = (1/M) ∑_{edges} Ψ(f x, f y)` -/

/-- The transposition graph on `D_n` (vertices: Dyck words; edges: legal transpositions). -/
def dyckGraph (n : ℕ) : SimpleGraph (DyckWordN n) where
  Adj := Adj n
  symm := ⟨fun _ _ h => adj_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (dyckGraph n).Adj := fun x y =>
  inferInstanceAs (Decidable (Adj n x y))

/-- The inner product of `L²(π)`, `π` uniform: `⟨g, h⟩_π = (1/M) ∑_x g x h x`. -/
noncomputable def piInner (n : ℕ) (g h : DyckWordN n → ℝ) : ℝ :=
  (∑ x, g x * h x) / (Fintype.card (DyckWordN n) : ℝ)

lemma psi_comm (a b : ℝ) : psi a b = psi b a := by unfold psi; ring

/-- `Ψ(f x, f y)` as a function of the unordered pair `{x, y}`. -/
noncomputable def psiEdge (n : ℕ) (f : DyckWordN n → ℝ) : Sym2 (DyckWordN n) → ℝ :=
  Sym2.lift ⟨fun x y => psi (f x) (f y), fun _ _ => psi_comm _ _⟩

/-- Swapping the roles of `x` and `y` in a double sum over ordered adjacent pairs. -/
lemma sum_adj_swap (n : ℕ) (F : DyckWordN n → DyckWordN n → ℝ) :
    (∑ x, ∑ y, if Adj n x y then F y x else 0) = ∑ x, ∑ y, if Adj n x y then F x y else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : Adj n x y
  · rw [if_pos h, if_pos (adj_symm h)]
  · rw [if_neg h, if_neg (fun h' => h (adj_symm h'))]

/-- **Summing over ordered adjacent pairs counts every edge twice.** -/
lemma sum_adj_eq_two_mul_sum_edges (n : ℕ) (F : Sym2 (DyckWordN n) → ℝ) :
    (∑ x, ∑ y, if Adj n x y then F s(x, y) else 0)
      = 2 * ∑ e ∈ (dyckGraph n).edgeFinset, F e := by
  classical
  have hA : (∑ x, ∑ y, if Adj n x y then F s(x, y) else 0)
      = ∑ d : (dyckGraph n).Dart, F d.edge := by
    rw [← Fintype.sum_prod_type' (f := fun x y => if Adj n x y then F s(x, y) else 0),
      ← Finset.sum_filter]
    refine (Finset.sum_bij' (fun d _ => (d.fst, d.snd))
      (fun xy h => (⟨xy, (Finset.mem_filter.1 h).2⟩ : (dyckGraph n).Dart)) ?_ ?_ ?_ ?_ ?_).symm
    · intro d _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, d.adj⟩
    · intro _ _; exact Finset.mem_univ _
    · intro d _; rfl
    · intro xy _; rfl
    · intro d _; rfl
  have hB : (∑ d : (dyckGraph n).Dart, F d.edge) = ∑ e ∈ (dyckGraph n).edgeFinset, 2 * F e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (dyckGraph n).edgeFinset)
      (g := fun d : (dyckGraph n).Dart => d.edge)
      (fun d _ => SimpleGraph.mem_edgeFinset.2 d.edge_mem)]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F e) (fun d hd => by
      rw [(Finset.mem_filter.1 hd).2]), Finset.sum_const,
      (dyckGraph n).dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.1 he), nsmul_eq_mul]
    norm_num
  rw [hA, hB, Finset.mul_sum]

/-- **Polarised energy identity**: `∑_x f(x) (L_n g)(x) = ½ ∑_{x ∼ y} (f x − f y)(g x − g y)`
(ordered pairs). -/
theorem sum_mul_lap (n : ℕ) (f g : DyckWordN n → ℝ) :
    ∑ x, f x * SectorDec.lap n g x
      = (1 / 2) * ∑ x, ∑ y, if Adj n x y then (f x - f y) * (g x - g y) else 0 := by
  have hsplit : (∑ x, ∑ y, if Adj n x y then (f x - f y) * (g x - g y) else 0)
      = (∑ x, ∑ y, if Adj n x y then f x * (g x - g y) else 0)
        + ∑ x, ∑ y, if Adj n x y then f y * (g y - g x) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [hsplit, sum_adj_swap n (fun a b => f a * (g a - g b))]
  simp only [SectorDec.lap, Finset.mul_sum]
  rw [← two_mul, ← mul_assoc]
  norm_num

/-- `dirich n f = ∑_x f(x) (L_n f)(x)`, i.e. `dirich` is the unnormalised `⟨f, L_n f⟩`. -/
theorem dirich_eq_sum_mul_lap (n : ℕ) (f : DyckWordN n → ℝ) :
    dirich n f = ∑ x, f x * SectorDec.lap n f x := by
  rw [sum_mul_lap, dirich, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- **Paper eq. `(eq:edgeform)`.** With `𝒟_n(f) = ⟨f, L_n log f⟩_π`:
`𝒟_n(f) = (1/M) ∑_{{x,y} edge} Ψ(f x, f y)`, and this is `DyckCert.diss n f`.
The paper states it for strictly positive densities `f`; as an algebraic identity it holds
for every `f : D_n → ℝ` (with Lean's `Real.log`), so no positivity hypothesis is needed. -/
theorem eq_edgeform (n : ℕ) (f : DyckWordN n → ℝ) :
    piInner n f (SectorDec.lap n fun y => Real.log (f y))
        = (∑ e ∈ (dyckGraph n).edgeFinset, psiEdge n f e) / (Fintype.card (DyckWordN n) : ℝ) ∧
      piInner n f (SectorDec.lap n fun y => Real.log (f y)) = diss n f := by
  have hE : (∑ x, ∑ y, if Adj n x y then psi (f x) (f y) else 0)
      = 2 * ∑ e ∈ (dyckGraph n).edgeFinset, psiEdge n f e :=
    sum_adj_eq_two_mul_sum_edges n (psiEdge n f)
  have hL : (∑ x, f x * SectorDec.lap n (fun y => Real.log (f y)) x)
      = ∑ e ∈ (dyckGraph n).edgeFinset, psiEdge n f e := by
    have h2 : (∑ e ∈ (dyckGraph n).edgeFinset, psiEdge n f e)
        = (1 / 2) * ∑ x, ∑ y, if Adj n x y then psi (f x) (f y) else 0 := by
      rw [hE]; ring
    rw [sum_mul_lap, h2]
    simp only [psi]
  have h1 : piInner n f (SectorDec.lap n fun y => Real.log (f y))
      = (∑ e ∈ (dyckGraph n).edgeFinset, psiEdge n f e) / (Fintype.card (DyckWordN n) : ℝ) := by
    rw [piInner, hL]
  refine ⟨h1, ?_⟩
  rw [h1, diss, hE, mul_div_mul_left _ _ (two_ne_zero)]

end Laplacian
end DyckCert
