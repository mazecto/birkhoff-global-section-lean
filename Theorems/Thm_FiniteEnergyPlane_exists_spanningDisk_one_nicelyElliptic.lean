import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight sphere II), Theorem 3.1; Hryniewicz (2014), Theorem 3.1. Let `P` be a
prime periodic orbit of self-linking number `-1` whose image has a spanning disk. Then its image has a spanning disk
whose characteristic field has exactly one zero, positive and nicely elliptic. -/
theorem exists_spanningDisk_one_nicelyElliptic (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1)) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ →
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₀ : ℂ),
      IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e' ρ' ∧ HasNicelyEllipticPoint e' z₀ ρ' := by
  sorry

end FiniteEnergyPlane
