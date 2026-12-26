import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_mono
import Theorems.Thm_BirkhoffGlobalSection_left_component_dynamically_convex_of_positive_tangential_hessian

section




namespace BirkhoffGlobalSection.CRange

open BirkhoffGlobalSection

private theorem heavy (μ c : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : 1 / 50 - firstCriticalValue μ ≤ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  have hμ1 : μ < 1 := by linarith
  exact left_component_dynamically_convex_of_positive_tangential_hessian μ c hμ0 hμ1
    (by unfold belowFirstCriticalValue; linarith)
    (positive_tangential_hessian_mono μ _ c hμ1 hc (positive_tangential_hessian_above_critical μ hμ0 hμ))

end BirkhoffGlobalSection.CRange

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2)
    (hc : 1 / 50 - firstCriticalValue μ ≤ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) :=
  BirkhoffGlobalSection.CRange.heavy μ c hμ0 hμ hc

end

namespace BirkhoffGlobalSection

/-- Dynamical convexity around the heavy primary away from the critical energy: for every mass ratio `0 < μ ≤ 1/2`
and every `c` with `c + firstCriticalValue μ ≥ 1/50`, the Levi-Civita flow on the selected component is dynamically
convex. -/
theorem left_component_dynamically_convex_heavy_away_from_critical (μ c : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2)
    (hc : 1 / 50 - firstCriticalValue μ ≤ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  first
  | exact _root_.solution μ c hμ0 hμ hc
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
