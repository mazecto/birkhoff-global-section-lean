import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
open BirkhoffGlobalSection
open scoped ContDiff

theorem BirkhoffGlobalSection.left_energy_component_smooth_radial_chart
    (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) :
    ∃ G : Phase → Phase,
      (∀ u ∈ unitThreeSphere, ContDiffAt ℝ ∞ G u ∧ G u ∈ leftEnergyComponent μ c ∧
        radialNormalize (G u) = u ∧ G (-u) = -G u ∧ ∃ r : ℝ, 0 < r ∧ G u = r • u) ∧
      (∀ y ∈ leftEnergyComponent μ c, G (radialNormalize y) = y) := by sorry
