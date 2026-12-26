import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.ExponentialBounds

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

/-- Monotonicity lemma near a complex structure on a real inner product space. Let `J₀` be a
complex structure with `‖J₀‖ ≤ β`. There are `c, κ > 0` (depending only on `β`) such that the
following holds. Let `Λ ≥ 0`, `S > 0` with `Λ S ≤ κ`, `q ∈ F`, `U ⊆ ℂ` open and `u` a `C²` map on
`U` with `∂ₜu = A(z) ∂ₛu` and `‖A(z) - J₀‖ ≤ Λ ‖u z - q‖` wherever `‖u z - q‖ < S`. Assume the sets
`{z ∈ U | ‖u z - q‖ ≤ ρ}` are compact for `ρ < S`, and `u z₁ = q`, `Du(z₁) ≠ 0` for some
`z₁ ∈ U`. Then `∫_U ‖Du‖² ≥ c S²`. -/
theorem energy_ge_of_almostComplex {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (β : ℝ) :
    ∃ c > 0, ∃ κ > 0, ∀ J₀ : F →L[ℝ] F, J₀.comp J₀ = -ContinuousLinearMap.id ℝ F → ‖J₀‖ ≤ β →
      ∀ Λ S : ℝ, 0 ≤ Λ → 0 < S → Λ * S ≤ κ →
      ∀ (q : F) (U : Set ℂ) (u : ℂ → F) (A : ℂ → F →L[ℝ] F), IsOpen U → ContDiffOn ℝ 2 u U →
      (∀ z ∈ U, ‖u z - q‖ < S → fderiv ℝ u z Complex.I = A z (fderiv ℝ u z 1) ∧
        ‖A z - J₀‖ ≤ Λ * ‖u z - q‖) →
      (∀ ρ, ρ < S → IsCompact {z | z ∈ U ∧ ‖u z - q‖ ≤ ρ}) →
      (∃ z₁ ∈ U, u z₁ = q ∧ fderiv ℝ u z₁ ≠ 0) →
      ENNReal.ofReal (c * S ^ 2) ≤ ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  sorry

end FiniteEnergyPlane
