import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Mathlib.Topology.Instances.Matrix

namespace BirkhoffGlobalSection.TangentialHessian

/-- Explicit first and second derivatives of the Levi-Civita Hamiltonian away from the
second collision, and continuity of the explicit formulas there. -/
theorem leviCivita_explicit_derivatives (μ c : ℝ) :
    (∀ s ∈ U, ∀ i : Fin 4,
      partialDerivative (leviCivitaHamiltonian μ c) s i = kGrad μ c s i) ∧
    (∀ s ∈ U, ∀ u v : Phase,
      fderiv ℝ (fun x => fderiv ℝ (leviCivitaHamiltonian μ c) x u) s v =
        ∑ k, ∑ l, u k * v l * kHess μ c s k l) ∧
    ContinuousOn (kGrad μ c) U ∧ ContinuousOn (kHess μ c) U := by sorry

end BirkhoffGlobalSection.TangentialHessian
