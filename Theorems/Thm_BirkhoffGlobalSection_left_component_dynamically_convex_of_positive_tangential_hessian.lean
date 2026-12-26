import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Theorems.Thm_BirkhoffGlobalSection_dynamically_convex_on_strictly_convex_star_shaped_points
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos
import Mathlib

section




namespace BirkhoffGlobalSection

private theorem dynamically_convex_of_hessian_aux (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (h : HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c)) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by 
  intro x T hx
  refine dynamically_convex_on_strictly_convex_star_shaped_points _ x T
    ⟨hx.1, fun t => ⟨⟨?_, ?_⟩, ?_⟩, hx.2.2⟩
  · rintro s rfl; exact h.1 _ (hx.2.1 t)
  · rintro s rfl; exact h.2 _ (hx.2.1 t)
  · exact left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc _ (hx.2.1 t)

end BirkhoffGlobalSection

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (h : HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c)) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) :=
  dynamically_convex_of_hessian_aux μ c hμ0 hμ1 hc h

end

namespace BirkhoffGlobalSection

/-- Below the first critical value, positivity of the tangential Hessian of the Levi-Civita Hamiltonian
along the selected component implies that its flow there is dynamically convex. -/
theorem left_component_dynamically_convex_of_positive_tangential_hessian (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (h : HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c)) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  first
  | exact _root_.solution μ c hμ0 hμ1 hc h
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
