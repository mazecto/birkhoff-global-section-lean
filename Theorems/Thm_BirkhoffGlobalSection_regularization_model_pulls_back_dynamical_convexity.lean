import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Definitions.Def_BirkhoffGlobalSection_RegularizationModel

namespace BirkhoffGlobalSection

/-- Dynamical convexity does not depend on the regularization. If the model
Hamiltonian flow of a regularization model is dynamically convex on a set `S`,
then the Levi-Civita flow is dynamically convex on the part of the selected
subcritical component that the model maps into `S`. Closed Levi-Civita orbits
are carried to reparametrized closed model orbits, and the transverse winding
is unchanged because the coordinate change is symplectic up to a positive
constant, the time change is positive, and the component is a three-sphere. -/
theorem regularization_model_pulls_back_dynamical_convexity
    (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (M : RegularizationModel μ c) (S : Set Phase)
    (hS : IsDynamicallyConvexOn M.modelHamiltonian S) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c)
      (leftEnergyComponent μ c ∩ M.toModel ⁻¹' S) := by sorry

end BirkhoffGlobalSection
