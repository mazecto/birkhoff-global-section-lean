import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- `C^∞` exponential decay on a cylindrical end only depends on the function far out: if `f`
decays like `e^{-bs}` in `C^∞` and `g (s, t) = f (s, t)` for all `s > s₀` and all `t`, then `g`
decays like `e^{-bs}` in `C^∞`. -/
theorem expDecayCInfty_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ → F} {b s₀ : ℝ} (hf : ExpDecayCInfty f b)
    (h : ∀ s > s₀, ∀ t, g (s, t) = f (s, t)) : ExpDecayCInfty g b := by
  sorry

end FiniteEnergyPlane
