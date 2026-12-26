import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Lecture 5 (§ 5.8, pp. 102–103), trivial line bundle over `S¹`: let `S` be a loop of
symmetric `2 × 2` matrices and `β : S¹ → ℂ \ {0}` a continuous loop of winding number `w` such
that the asymptotic operator `η ↦ -J₀ η' - S η - σ β η̄` is nondegenerate for every `σ ≥ 0`.
Then `μ_CZ(-J₀ ∂ₜ - S) = w`. -/
theorem asymptoticCZIndex_eq_winding_of_antilinear (S : ℝ → Mat 1) (hS : IsSymLoop S)
    (β : ℝ → ℂ) (hβ : Continuous β) (hper : Function.Periodic β 1) (hnz : ∀ t, β t ≠ 0)
    (hnd : ∀ σ : ℝ, 0 ≤ σ → IsNondegenerate (fun t => S t + σ • antilinearMat (β t)))
    (w : ℤ) (θ : ℝ → ℝ) (hθ : Continuous θ)
    (harg : ∀ t, β t = ‖β t‖ * Complex.exp (θ t * Complex.I))
    (hw : θ 1 - θ 0 = 2 * Real.pi * w) :
    asymptoticCZIndex S = w := by
  sorry

end CauchyRiemannIndex
