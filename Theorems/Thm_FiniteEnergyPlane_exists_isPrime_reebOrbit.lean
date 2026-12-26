import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The case `n = 1` and `HryniewiczCriterion`, for prime orbits. Every prime periodic orbit `P` of `X_{H₀}` on a
strictly star-shaped level has, after `ofR4`, the same image as a prime periodic Reeb orbit, whose period is the action
of `P`. -/
theorem exists_isPrime_reebOrbit (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀) (hP : P.IsPrime) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∃ Q : ReebOrbit H, Q.IsPrime ∧ Set.range Q.x = Set.range (fun τ => ofR4 (P.x τ)) ∧
      Q.T = ∫ τ in (0 : ℝ)..P.T, liouville (ofR4 (P.x τ)) (deriv (fun s => ofR4 (P.x s)) τ) := by
  sorry

end FiniteEnergyPlane
