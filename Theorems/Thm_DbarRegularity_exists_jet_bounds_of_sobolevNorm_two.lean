import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace DbarRegularity

open MeasureTheory Metric
open scoped ENNReal NNReal

/-- For `2 < p < ∞` and a finite-dimensional real normed space `E`, there is a constant `C` such that every
`φ : ℂ → E` that is `C²` on the closed unit disk `D̄` satisfies, with `‖φ‖ = ‖φ‖_{W^{2,p}(D)}`:
`‖φ(z)‖ ≤ C ‖φ‖` for `z ∈ D̄`, `‖Dφ(z)‖ ≤ C ‖φ‖` for `z` in the open disk `D`, and the `L^p(D)` norm of the
derivative of the `1`-jet `z ↦ (φ z, Dφ z)` is at most `C ‖φ‖`. -/
theorem exists_jet_bounds_of_sobolevNorm_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ φ : ℂ → E, ContDiffOn ℝ 2 φ (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ENNReal.ofReal ‖φ z‖ ≤ C * sobolevNorm 2 p (ball 0 1) φ) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖fderiv ℝ φ z‖ ≤ C * sobolevNorm 2 p (ball 0 1) φ) ∧
      eLpNorm (fun z => fderiv ℝ (fun w => (φ w, fderiv ℝ φ w)) z) p (volume.restrict (ball 0 1)) ≤
        C * sobolevNorm 2 p (ball 0 1) φ := by
  sorry

end DbarRegularity
