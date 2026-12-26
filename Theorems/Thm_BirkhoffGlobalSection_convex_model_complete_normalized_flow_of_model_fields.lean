import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
import Mathlib.Analysis.Convex.GaugeRescale
open BirkhoffGlobalSection Set
open scoped Topology ContDiff

theorem BirkhoffGlobalSection.convex_model_complete_normalized_flow_of_model_fields {μ c : ℝ}
    (M : BirkhoffGlobalSection.ConvexRegularizationModel μ c)
    {φ : Flow ℝ (BirkhoffGlobalSection.LeftEnergyState μ c)}
    (D : BirkhoffGlobalSection.ConvexModelDynamics M φ)
 :
    ∃ newFlow : Flow ℝ (BirkhoffGlobalSection.ConvexModelState M),
      ∀ s t,
        HasDerivAt (fun v => (newFlow v s : BirkhoffGlobalSection.Phase))
          ((BirkhoffGlobalSection.phaseRadialContact (newFlow t s)
            (BirkhoffGlobalSection.hamiltonianVectorField M.modelHamiltonian (newFlow t s)))⁻¹ •
              BirkhoffGlobalSection.hamiltonianVectorField M.modelHamiltonian (newFlow t s)) t := by sorry
