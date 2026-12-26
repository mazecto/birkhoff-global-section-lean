import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- A non-degenerate periodic orbit is isolated, uniformly in parameters: let `P` be a non-degenerate periodic
orbit of `G 0`, where all members of the smooth family `G ε` have the same `1`-jet along `P`. If orbits `R k`
of `G (e k)`, `e k → 0`, converge to `P` in starting point and period, then `R k` starts on the image of `P`
for all large `k`. -/
theorem eventually_mem_image_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : E → R4 → ℝ) (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2)
    (r : ℝ) (hr : ∀ ε y, G ε y = 1 → ‖y‖ < r) (hS : IsStrictlyStarShapedLevel (G 0))
    (P : PeriodicOrbit (G 0))
    (hjet : ∀ ε t, G ε (P.x t) = G 0 (P.x t) ∧ fderiv ℝ (G ε) (P.x t) = fderiv ℝ (G 0) (P.x t))
    (hnd : ∀ Y : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow (G 0) P.x Y →
      ∀ v : Fin 2 → ℝ, (linearizedXiPath (G 0) P Y 1).mulVec v = v → v = 0)
    (e : ℕ → E) (he : Tendsto e atTop (𝓝 0)) (R : ∀ k, PeriodicOrbit (G (e k)))
    (hT : Tendsto (fun k => (R k).T) atTop (𝓝 P.T))
    (hx : Tendsto (fun k => (R k).x 0) atTop (𝓝 (P.x 0))) :
    ∀ᶠ k in atTop, (R k).x 0 ∈ P.image := by sorry

end HryniewiczCriterion
