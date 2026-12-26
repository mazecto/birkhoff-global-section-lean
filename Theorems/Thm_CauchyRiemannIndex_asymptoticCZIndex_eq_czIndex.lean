import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- For a nondegenerate loop `S` of symmetric matrices with fundamental solution `Ψ`, the
Conley–Zehnder index of the asymptotic operator `-J₀ ∂ₜ - S` is the Conley–Zehnder index of the
path `Ψ|[0, 1]`. -/
theorem asymptoticCZIndex_eq_czIndex (n : ℕ) (S : ℝ → Mat n) (hS : IsSymLoop S)
    (hnd : IsNondegenerate S) (Ψ : ℝ → Mat n) (hΨ : IsFundamentalSolution S Ψ)
    (ψ : C(unitInterval, Mat n)) (hψ : ∀ t : unitInterval, ψ t = Ψ t) :
    asymptoticCZIndex S = czIndex ψ := by
  sorry

end CauchyRiemannIndex
