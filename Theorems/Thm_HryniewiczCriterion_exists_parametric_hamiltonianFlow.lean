import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- A smooth flow for a smooth finite-dimensional family of Hamiltonians `G ε` whose levels `{G ε = 1}` lie in one
ball: one smooth map `Φ ε t x`, a flow in `t`, which for `‖ε‖ < 1` moves the points of every trajectory of
`G ε` along it. Its spatial differential is the linearized flow, and its differential in `(ε, x)` solves the
variational equation. -/
theorem exists_parametric_hamiltonianFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : E → R4 → ℝ) (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2)
    (r : ℝ) (hr : ∀ ε y, G ε y = 1 → ‖y‖ < r) :
    ∃ Φ : E → ℝ → R4 → R4, ContDiff ℝ ∞ (fun q : E × ℝ × R4 => Φ q.1 q.2.1 q.2.2) ∧
      (∀ ε s t x, Φ ε s (Φ ε t x) = Φ ε (s + t) x) ∧
      ∀ ε : E, ‖ε‖ < 1 → ∀ y : ℝ → R4, IsTrajectory (G ε) y →
        (∀ s t, Φ ε s (y t) = y (t + s)) ∧
        IsLinearizedFlow (G ε) y (fun t => fderiv ℝ (Φ ε t) (y 0)) ∧
        ∀ (e : E) (v : R4),
          fderiv ℝ (fun q : E × R4 => Φ q.1 0 q.2) (ε, y 0) (e, v) = v ∧
          ∀ t, HasDerivAt (fun t => fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))
            (fderiv ℝ (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) (ε, y t)
              (e, fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))) t := by sorry

end HryniewiczCriterion
