/-
Statements shared by several parts of the development.

These are *definitions of propositions only*.  Each is proved in its own module:

* `MatroidPoincare.Statement`  — proved in `Dyckcert/SpectralGap/MatroidPoincare.lean`
  (paper §`sec:matroid`, "The matroid step, from scratch", eq. `eq:deletion`).
* `AllCutFrame n`              — proved in `Dyckcert/SpectralGap/AllCutFrame.lean`
  (paper Lemma `lem:allcutframe`).

Conventions (as in `Sectors.lean`): unnormalised sums over `DyckWordN n`
(uniform measure), so `Var` ↦ `∑ x, (f x − mean)²` and
`⟨f, L_n f⟩` ↦ `dirich n f = ∑ x, ∑ y, [Adj x y] (f x − f y)² / 2`.
-/
import Dyckcert.TowardsUpperBound.OneSided
namespace DyckCert

open Finset

namespace MatroidPoincare

/-- Unnormalised variance `∑_{z ∈ C} (g z − mean_C g)²` (it is `0` on the empty family). -/
noncomputable def varSum {β : Type*} (C : Finset β) (g : β → ℝ) : ℝ :=
  ∑ z ∈ C, (g z - (∑ w ∈ C, g w) / C.card) ^ 2

/-- The facets of a basis family: all sets `B.erase e` with `B ∈ ℬ`, `e ∈ B`. -/
def facets {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α)) : Finset (Finset α) :=
  ℬ.biUnion fun B => B.image fun e => B.erase e

/-- The completions of `T` in `ℬ`: the bases containing `T`. -/
def completions {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α)) (T : Finset α) :
    Finset (Finset α) :=
  ℬ.filter fun B => T ⊆ B

/-- **Matroid Poincaré inequality** (variance form of the down–up spectral gap `1/r`).
For a nonempty family `ℬ` of `r`-sets satisfying the basis-exchange axiom (the bases
of a matroid) and every `g`,
`∑_{B ∈ ℬ} (g B − ḡ)² ≤ ∑_{T facet} ∑_{B ⊇ T} (g B − ḡ_T)²`.
Equivalently `Var(g) ≤ r · E[Var(g | J)]` for `J` a uniform element deleted from a
uniform basis: paper eq. (deletion), proved from scratch in the paper. -/
def Statement : Prop :=
  ∀ (α : Type) [DecidableEq α] (ℬ : Finset (Finset α)) (r : ℕ),
    ℬ.Nonempty → (∀ B ∈ ℬ, B.card = r) → OneSided.BasisExchange ℬ →
    ∀ g : Finset α → ℝ,
      varSum ℬ g ≤ ∑ T ∈ facets ℬ, varSum (completions ℬ T) g

end MatroidPoincare

/-- **All-cut variance bound** (paper Lemma `lem:allcutframe`), unnormalised:
`∑_{k=0}^{2n} ∑_x (f x − E[f | H_k](x))² ≥ (4(n+1)/3) ∑_x (f x − mean f)²`,
where `H_k` is the height after `k` steps. -/
def AllCutFrame (n : ℕ) : Prop :=
  ∀ f : DyckWordN n → ℝ,
    4 * ((n : ℝ) + 1) / 3 * ∑ x, (f x - avgOn n univ f) ^ 2 ≤
      ∑ k ∈ range (2 * n + 1), ∑ x,
        (f x - condAvg n (fun y : DyckWordN n => height n y.1 k) f x) ^ 2

end DyckCert
