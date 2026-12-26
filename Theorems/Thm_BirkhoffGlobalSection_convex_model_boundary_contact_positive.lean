import Definitions.Def_BirkhoffGlobalSection_ConvexRegularizationModel
import Definitions.Def_BirkhoffGlobalSection_TransverseHopf

open BirkhoffGlobalSection Filter Set
open scoped ContDiff Topology

theorem BirkhoffGlobalSection.convex_model_boundary_contact_positive {μ c : ℝ}
    (M : ConvexRegularizationModel μ c) :
    ∀ y ∈ frontier M.body,
      0 < phaseRadialContact y (hamiltonianVectorField M.modelHamiltonian y) := by sorry
