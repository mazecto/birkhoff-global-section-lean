import Definitions.Def_BirkhoffGlobalSection_ConvexRegularizationModel
import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
import Mathlib.Analysis.Convex.GaugeRescale

open BirkhoffGlobalSection Filter Set
open scoped ContDiff Topology

theorem BirkhoffGlobalSection.convex_model_smooth_radial_chart {μ c : ℝ} (M : ConvexRegularizationModel μ c) :
    let G : Phase → Phase := fun u => (gauge M.body u)⁻¹ • u
    (∀ y ∈ frontier M.body,
      ContDiffAt ℝ ∞ radialNormalize y ∧ radialNormalize y ∈ unitThreeSphere ∧
        G (radialNormalize y) = y) ∧
    (∀ u ∈ unitThreeSphere,
      ContDiffAt ℝ ∞ G u ∧ G u ∈ frontier M.body ∧ radialNormalize (G u) = u) := by sorry
