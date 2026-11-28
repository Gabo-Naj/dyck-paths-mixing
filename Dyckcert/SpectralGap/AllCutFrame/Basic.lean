/-
The conditional-average toolkit used by the all-cut bound
(paper Lemma `lem:allcutframe`).

`condAvg n key f` is the orthogonal projection (for the uniform measure, unnormalised
sums) onto `key`-measurable functions.  We record the facts used throughout:
measurability, idempotence, self-adjointness, Pythagoras, invariance under
equivalent keys, and the behaviour on a constant key.
-/
import Dyckcert.SpectralGap.Statements
import Dyckcert.TowardsUpperBound.Marginals
import Dyckcert.SpectralGap.OddSector
namespace DyckCert
namespace ACF

open Finset

variable {n : ℕ}

/-- `g` is a function of `key`. -/
def Meas {κ : Type*} (key : DyckWordN n → κ) (g : DyckWordN n → ℝ) : Prop :=
  ∀ x y, key x = key y → g x = g y

lemma condAvg_meas {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) : Meas key (condAvg n key f) := by
  intro x y h
  simp only [condAvg, h]

/-- A `key`-measurable function is its own conditional average. -/
lemma condAvg_of_meas {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    {g : DyckWordN n → ℝ} (hg : Meas key g) (x : DyckWordN n) :
    condAvg n key g x = g x := by
  simp only [condAvg, avgOn]
  have hmem : x ∈ univ.filter (fun y => key y = key x) := by simp
  have hpos : (0 : ℝ) < ((univ.filter fun y => key y = key x).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hmem⟩
  have hsum : ∑ y ∈ univ.filter (fun y => key y = key x), g y
      = ((univ.filter fun y => key y = key x).card : ℝ) * g x := by
    rw [Finset.sum_congr rfl (g := fun _ => g x), Finset.sum_const, nsmul_eq_mul]
    intro y hy
    rw [Finset.mem_filter] at hy
    exact hg y x hy.2
  rw [hsum]
  field_simp

/-- `⟨f, P g⟩ = ⟨P f, P g⟩`. -/
lemma sum_mul_condAvg {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f g : DyckWordN n → ℝ) :
    ∑ x, f x * condAvg n key g x = ∑ x, condAvg n key f x * condAvg n key g x :=
  TwoEnded.sum_measurable_mul n key f (condAvg n key g) (condAvg_meas key g)

/-- Self-adjointness: `⟨f, P g⟩ = ⟨P f, g⟩`. -/
lemma condAvg_selfAdj {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f g : DyckWordN n → ℝ) :
    ∑ x, f x * condAvg n key g x = ∑ x, condAvg n key f x * g x := by
  rw [sum_mul_condAvg]
  have := sum_mul_condAvg key g f
  rw [Finset.sum_congr rfl (fun x _ => mul_comm (condAvg n key f x) (g x)), this]
  exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)

/-- Against a `key`-measurable `φ`, `f` and `P f` agree. -/
lemma sum_mul_meas {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f φ : DyckWordN n → ℝ) (hφ : Meas key φ) :
    ∑ x, f x * φ x = ∑ x, condAvg n key f x * φ x :=
  TwoEnded.sum_measurable_mul n key f φ hφ

/-- Pythagoras: `‖f − P f‖² = ‖f‖² − ‖P f‖²`. -/
lemma pythag {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) :
    ∑ x, (f x - condAvg n key f x) ^ 2 = ∑ x, f x ^ 2 - ∑ x, condAvg n key f x ^ 2 := by
  have h := sum_mul_condAvg key f f
  have e : ∀ x, (f x - condAvg n key f x) ^ 2
      = f x ^ 2 - 2 * (f x * condAvg n key f x) + condAvg n key f x ^ 2 := fun x => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  simp only [sq]
  ring

/-- Conditioning commutes with subtracting a constant. -/
lemma condAvg_sub_const {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (c : ℝ) (x : DyckWordN n) :
    condAvg n key (fun y => f y - c) x = condAvg n key f x - c := by
  simp only [condAvg, avgOn, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmem : x ∈ univ.filter (fun y => key y = key x) := by simp
  have hpos : (0 : ℝ) < ((univ.filter fun y => key y = key x).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hmem⟩
  field_simp

/-- For a constant key, conditioning is the global average. -/
lemma condAvg_const_key {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (hkey : ∀ x y, key x = key y) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    condAvg n key f x = avgOn n univ f := by
  simp only [condAvg]
  congr 1
  ext y
  simp [hkey y x]

/-- Keys with the same fibres give the same conditional average. -/
lemma condAvg_congr_key {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']
    (key₁ : DyckWordN n → κ) (key₂ : DyckWordN n → κ')
    (h : ∀ x y, key₁ x = key₁ y ↔ key₂ x = key₂ y) (f : DyckWordN n → ℝ) :
    condAvg n key₁ f = condAvg n key₂ f := by
  funext x
  simp only [condAvg]
  congr 1
  ext y
  simp [h y x]

/-- The conditional average preserves the total sum. -/
lemma sum_condAvg' {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (f : DyckWordN n → ℝ) : ∑ x, condAvg n key f x = ∑ x, f x :=
  TwoEnded.sum_condAvg n key f

end ACF
end DyckCert
