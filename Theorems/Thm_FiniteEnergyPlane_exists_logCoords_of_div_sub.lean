import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff Real

/-- Cylindrical coordinates of a map asymptotic to `z ↦ κ z`. If `χ(z)/z - κ` decays like `e^{-bs}`
in `C^∞` in the coordinates `z = e^{2π(s+it)}` (`κ ≠ 0`, `b > 0`), then far out
`χ(e^{2π(s+it)}) = e^{2π(s' + it')}` with `(s', t') = (s, t) + (log |κ|, arg κ)/(2π) + E(s, t)`,
where `E` decays like `e^{-bs}` in `C^∞`. -/
theorem exists_logCoords_of_div_sub (χ : ℂ → ℂ) (κ : ℂ) (hκ : κ ≠ 0) (b : ℝ) (hb : 0 < b)
    (has : ExpDecayCInfty (fun p : ℝ × ℝ => χ (cylInf p.1 p.2) / cylInf p.1 p.2 - κ) b) :
    ∃ (E : ℝ × ℝ → ℝ × ℝ) (S : ℝ), ExpDecayCInfty E b ∧ ∀ s ≥ S, ∀ t : ℝ,
      χ (cylInf s t) =
        cylInf ((s, t) + (Real.log ‖κ‖ / (2 * π), Complex.arg κ / (2 * π)) + E (s, t)).1
          ((s, t) + (Real.log ‖κ‖ / (2 * π), Complex.arg κ / (2 * π)) + E (s, t)).2 := by
  sorry

end FiniteEnergyPlane
