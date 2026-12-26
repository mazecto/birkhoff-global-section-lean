import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_HryniewiczCriterion_GlobalSection

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), § 3.1. An unknotted periodic orbit of a strictly star-shaped level, transported to `V 1`
by `ofR4`, has a spanning disk parametrized slightly beyond its boundary, with the boundary oriented by `λ₀`. -/
theorem exists_spanningDisk_of_isUnknotted (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hu : HryniewiczCriterion.IsUnknotted H₀ P) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ := by
  sorry

end FiniteEnergyPlane
