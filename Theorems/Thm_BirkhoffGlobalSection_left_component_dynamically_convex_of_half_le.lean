import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Theorems.Thm_BirkhoffGlobalSection_eh_left_regularization_subcritical
import Theorems.Thm_BirkhoffGlobalSection_eh_left_strictly_convex_of_half_le
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_of_half_le
import Theorems.Thm_BirkhoffGlobalSection_left_component_dynamically_convex_of_positive_tangential_hessian
import Theorems.Thm_BirkhoffGlobalSection_dynamically_convex_on_strictly_convex_star_shaped_points
import Theorems.Thm_BirkhoffGlobalSection_regularization_model_pulls_back_dynamical_convexity

section




namespace BirkhoffGlobalSection.CRange

open BirkhoffGlobalSection

private theorem light {μ c : ℝ} (h : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (hc1 : c < 14 / 5) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  have hμ0 : 0 < μ := by linarith
  obtain ⟨M, hM, him⟩ := eh_left_regularization_subcritical μ c hμ0 hμ1 hc
  have key := regularization_model_pulls_back_dynamical_convexity μ c hμ0 hμ1 hc M _
    (dynamically_convex_on_strictly_convex_star_shaped_points M.modelHamiltonian)
  have hsub : leftEnergyComponent μ c ⊆
      M.toModel ⁻¹' {y : Phase | IsStrictlyConvexStarShapedAt M.modelHamiltonian y} := by
    intro s hs
    show IsStrictlyConvexStarShapedAt M.modelHamiltonian (M.toModel s)
    rw [hM]
    exact eh_left_strictly_convex_of_half_le μ c h hμ1 hc hc1 _ (him ▸ Set.mem_image_of_mem _ hs)
  rwa [Set.inter_eq_left.mpr hsub] at key

private theorem of_half_le (μ c : ℝ) (h : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  rcases lt_or_ge c (14 / 5) with h1 | h1
  · exact light h hμ1 hc h1
  · exact left_component_dynamically_convex_of_positive_tangential_hessian μ c (by linarith) hμ1 hc
      (positive_tangential_hessian_of_half_le μ c h hμ1 h1)

end BirkhoffGlobalSection.CRange

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ) (hμ : 1 / 2 ≤ μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) :=
  BirkhoffGlobalSection.CRange.of_half_le μ c hμ hμ1 hc

end

namespace BirkhoffGlobalSection

/-- Dynamical convexity around the light primary at every subcritical energy: for every mass ratio
`1/2 ≤ μ < 1` and every `c` below the first critical value, the Levi-Civita flow on the selected component is
dynamically convex. -/
theorem left_component_dynamically_convex_of_half_le (μ c : ℝ) (hμ : 1 / 2 ≤ μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  first
  | exact _root_.solution μ c hμ hμ1 hc
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
