import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ContDiff

/-- Stein, *Singular Integrals*, Chapter III, § 1.3, Proposition 4 (p. 60): for `1 < p < ∞` there is
`A_p` such that every complex-valued `f` of class `C¹` with compact support in `ℝ²` satisfies
`‖∂f/∂x₁‖_p + ‖∂f/∂x₂‖_p ≤ A_p ‖∂f/∂x₁ + i ∂f/∂x₂‖_p`. -/
theorem cauchyRiemann_lp_plane (p : ℝ) (hp : 1 < p) :
    ∃ A : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
      eLpNorm (fun x => fderiv ℝ f x (EuclideanSpace.single 0 1)) (ENNReal.ofReal p) volume +
          eLpNorm (fun x => fderiv ℝ f x (EuclideanSpace.single 1 1)) (ENNReal.ofReal p) volume
        ≤ A * eLpNorm (fun x => fderiv ℝ f x (EuclideanSpace.single 0 1) +
            Complex.I * fderiv ℝ f x (EuclideanSpace.single 1 1)) (ENNReal.ofReal p) volume := by sorry

end DbarRegularity
