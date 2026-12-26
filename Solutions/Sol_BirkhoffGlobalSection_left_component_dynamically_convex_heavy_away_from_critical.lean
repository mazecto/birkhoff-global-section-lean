import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_mono
import Theorems.Thm_BirkhoffGlobalSection_left_component_dynamically_convex_of_positive_tangential_hessian



namespace BirkhoffGlobalSection.CRange

open BirkhoffGlobalSection

theorem heavy (μ c : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : 1 / 50 - firstCriticalValue μ ≤ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  have hμ1 : μ < 1 := by linarith
  exact left_component_dynamically_convex_of_positive_tangential_hessian μ c hμ0 hμ1
    (by unfold belowFirstCriticalValue; linarith)
    (positive_tangential_hessian_mono μ _ c hμ1 hc (positive_tangential_hessian_above_critical μ hμ0 hμ))

end BirkhoffGlobalSection.CRange

open BirkhoffGlobalSection

theorem solution (μ c : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2)
    (hc : 1 / 50 - firstCriticalValue μ ≤ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) :=
  BirkhoffGlobalSection.CRange.heavy μ c hμ0 hμ hc
