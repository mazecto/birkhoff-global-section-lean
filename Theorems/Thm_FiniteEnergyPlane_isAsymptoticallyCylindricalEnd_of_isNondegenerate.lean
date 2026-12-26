import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer–Wysocki–Zehnder: let `u` be a finite-energy `J̃`-holomorphic curve on the punctured disk
`D \ {0}` such that, along some sequence of radii `ρₖ → 0`, the loops `t ↦ proj(u(ρₖ e^{-2πit}))`
converge in `C^∞` to `t ↦ x(σTt + c)` for a nondegenerate periodic Reeb orbit `P = (x, T)` and
`σ = ±1`. Then `u` is asymptotically cylindrical over `P` with sign `σ` at the puncture, in the
cylindrical coordinates `cylEnd`. -/
theorem isAsymptoticallyCylindricalEnd_of_isNondegenerate {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (hP : P.IsNondegenerate)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k) (hρ0 : Tendsto ρ atTop (𝓝 0))
    (c : ℝ) (hconv : TendstoCInfty (fun k => loopInS H u (cwLoop 0 (ρ k)))
      (fun t => P.x (σ * P.T * t + c))) :
    IsAsymptoticallyCylindricalEnd H u cylEnd P σ := by
  sorry

end FiniteEnergyPlane
