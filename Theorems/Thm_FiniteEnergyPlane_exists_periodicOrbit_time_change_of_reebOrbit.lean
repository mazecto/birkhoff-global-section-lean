import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A periodic Reeb orbit `Q` on a strictly star-shaped level of `ℝ⁴`, in the time of the Hamiltonian flow: `ofR4 (R.x t) = Q.x (σ t)`
for a periodic orbit `R` of `H ∘ ofR4` and a smooth `σ` with `σ' > 0` and `σ (t + R.T) = σ t + Q.T`. The action of `R` is `Q.T`. -/
theorem exists_periodicOrbit_time_change_of_reebOrbit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ReebOrbit H) :
    ∃ (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (σ : ℝ → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧ σ 0 = 0 ∧ (∀ t, σ (t + R.T) = σ t + Q.T) ∧
      (∀ t, ofR4 (R.x t) = Q.x (σ t)) ∧
      Q.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) := by
  sorry

end FiniteEnergyPlane
