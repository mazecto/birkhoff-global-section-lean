import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff Real

/-- Asymptotics of the inverse. If `ψ` is a homeomorphism of `ℂ`, smooth with smooth inverse,
and `ψ(z)/z - κ` decays like `e^{-bs}` in `C^∞` in the cylindrical coordinates `z = e^{2π(s+it)}`,
with `κ ≠ 0` and `b > 0`, then `ψ⁻¹(z)/z - κ⁻¹` decays like `e^{-bs}` in `C^∞`. -/
theorem expDecayCInfty_symm_div_sub (ψ : ℂ ≃ₜ ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ContDiff ℝ ∞ ψ.symm) (κ : ℂ) (hκ : κ ≠ 0) (b : ℝ) (hb : 0 < b)
    (has : ExpDecayCInfty (fun p : ℝ × ℝ => ψ (cylInf p.1 p.2) / cylInf p.1 p.2 - κ) b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => ψ.symm (cylInf p.1 p.2) / cylInf p.1 p.2 - κ⁻¹) b := by
  sorry

end FiniteEnergyPlane
