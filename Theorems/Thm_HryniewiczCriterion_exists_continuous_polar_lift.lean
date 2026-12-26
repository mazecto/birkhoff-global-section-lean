import Mathlib.Topology.Instances.Real.Lemmas
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

namespace HryniewiczCriterion

/-- A continuous curve `z : ℝ → ℝ² \ {0}` has a continuous polar angle: `z t = ρ (cos θ(t), sin θ(t))` with
`ρ > 0` depending on `t` and `θ` continuous on all of `ℝ`. -/
theorem exists_continuous_polar_lift (z : ℝ → Fin 2 → ℝ) (hz : Continuous z) (h0 : ∀ t, z t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, ∃ ρ : ℝ, 0 < ρ ∧ z t = ρ • rotationVector (θ t) := by sorry

end HryniewiczCriterion
