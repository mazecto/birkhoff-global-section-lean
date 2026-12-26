import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- Let `P` be a periodic orbit of `H` and let `g ≥ 0` vanish along it with Hessian at `x(0)` positive in all
directions not tangent to `P`. Then the linearized return map of `P` on `ξ` for `H + ε g` has an iterate with a
nonzero fixed vector for only countably many `ε`. -/
theorem countable_degenerate_parameter {H g : R4 → ℝ} (hS : IsStrictlyStarShapedLevel H) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ y, 0 ≤ g y) (P : PeriodicOrbit H) (hgP : ∀ t, g (P.x t) = 0)
    (hpos : ∀ v, v ∉ Submodule.span ℝ {hamiltonianVectorField H (P.x 0)} →
      0 < fderiv ℝ (fderiv ℝ g) (P.x 0) v v)
    (Ps : ∀ ε : ℝ, PeriodicOrbit (fun y => H y + ε * g y)) (hx : ∀ ε, (Ps ε).x = P.x)
    (hT : ∀ ε, (Ps ε).T = P.T) (Y : ℝ → ℝ → (R4 →L[ℝ] R4))
    (hY : ∀ ε, IsLinearizedFlow (fun y => H y + ε * g y) (Ps ε).x (Y ε)) :
    {ε : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      (linearizedXiPath (fun y => H y + ε * g y) (Ps ε) (Y ε) 1 ^ n).mulVec v = v}.Countable := by sorry

end HryniewiczCriterion
