import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- If `f(s, t)` tends to `0` in `C^∞` as `s → +∞` (uniformly in `t`) and `‖f(s, t)‖ ≤ C e^{-δs}`
for `s ≥ s₀`, then `f` decays in `C^∞` like `e^{-bs}` for every rate `b < δ`. -/
theorem expDecayCInfty_of_tendstoZeroCInfty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (hf : TendstoZeroCInfty f) (δ C s₀ : ℝ)
    (hdec : ∀ s ≥ s₀, ∀ t : ℝ, ‖f (s, t)‖ ≤ C * Real.exp (-(δ * s))) :
    ∀ b < δ, ExpDecayCInfty f b := by
  sorry

end FiniteEnergyPlane
