import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u : ℂ → V n` and suppose that along some radii `ρ_k → 0⁺` the clockwise loops
`t ↦ proj(u(ρ_k e^{-2π i t}))` converge in `C^∞` to `t ↦ x(σ T t + c)` for a periodic Reeb orbit
`P = (x, T)` and `σ = ±1`. Then the puncture `0` of `u` on the punctured unit disc is not
removable. -/
theorem not_isRemovablePuncture_of_tendstoCInfty_loop {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (u : ℂ → V n)
    (P : ReebOrbit H) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) (c : ℝ)
    (hconv : TendstoCInfty (fun k => loopInS H u (cwLoop 0 (ρ k)))
      (fun t => P.x (σ * P.T * t + c))) :
    ¬ IsRemovablePuncture H J u 0 1 := by
  sorry

end FiniteEnergyPlane
