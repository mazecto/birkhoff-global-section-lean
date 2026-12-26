import Definitions.Def_BirkhoffGlobalSection_EHSubcritical
import Theorems.Thm_BirkhoffGlobalSection_eh_critical_form
import Theorems.Thm_BirkhoffGlobalSection_eh_left_strictly_convex_of_critical_form

section




namespace BirkhoffGlobalSection

private theorem eh_left_strictly_convex_of_half_le_aux (μ c : ℝ)
    (hμhalf : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) :
    ∀ y ∈ ehLeftEnergyComponent μ c, IsStrictlyConvexStarShapedAt (ehLeftHamiltonian μ c) y :=
  eh_left_strictly_convex_of_critical_form eh_critical_form μ c hμhalf hμ1 hc

end BirkhoffGlobalSection

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ)
    (hμhalf : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) (hc1 : c < 14 / 5) :
    ∀ y ∈ ehLeftEnergyComponent μ c, IsStrictlyConvexStarShapedAt (ehLeftHamiltonian μ c) y :=
  BirkhoffGlobalSection.eh_left_strictly_convex_of_half_le_aux μ c hμhalf hμ1 hc

end

namespace BirkhoffGlobalSection

/-- Strict convexity of the elliptic-hyperbolic component around the light primary, at every subcritical
energy with `c < 14/5`: for `1/2 ≤ μ < 1`, the selected zero-level component of the elliptic-hyperbolic
Hamiltonian is strictly convex and star-shaped at each of its points. -/
theorem eh_left_strictly_convex_of_half_le (μ c : ℝ)
    (hμhalf : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) (hc1 : c < 14 / 5) :
    ∀ y ∈ ehLeftEnergyComponent μ c, IsStrictlyConvexStarShapedAt (ehLeftHamiltonian μ c) y := by
  first
  | exact _root_.solution μ c hμhalf hμ1 hc hc1
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
