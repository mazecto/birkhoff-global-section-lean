import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Lemma 5.29 (p. 103): for `k ∈ ℤ` and `σ > 0`, the asymptotic operator
`η ↦ -J₀ ∂ₜη - π k η - σ e^{2πikt} η̄` on `C^∞(S¹, ℂ)` is nondegenerate and has Conley–Zehnder
index `k`. -/
theorem model_asymptotic_operator (k : ℤ) (σ : ℝ) (hσ : 0 < σ) :
    IsNondegenerate (fun t : ℝ => (Real.pi * k) • (1 : Mat 1) +
        σ • antilinearMat (Complex.exp (2 * Real.pi * k * t * Complex.I))) ∧
      asymptoticCZIndex (fun t : ℝ => (Real.pi * k) • (1 : Mat 1) +
        σ • antilinearMat (Complex.exp (2 * Real.pi * k * t * Complex.I))) = k := by
  sorry

end CauchyRiemannIndex
