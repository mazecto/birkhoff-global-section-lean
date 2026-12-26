import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_HryniewiczCriterion_Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The case `n = 1` and `HryniewiczCriterion`. Identify `HryniewiczCriterion.R4` with `V 1`
coordinatewise (both are `(q₁, p₁, q₂, p₂)`) by `toV`, and let `H = H₀ ∘ toV⁻¹`. Then the two notions
of a strictly star-shaped level agree, and for such `H₀` every periodic orbit `(x, T)` of `X_{H₀}` on
`H₀⁻¹(1)` has, after `toV`, the same image as a periodic Reeb orbit of `H` whose period is the action
`∫₀ᵀ λ₀(x) x'`; every periodic Reeb orbit of `H` arises in this way. -/
theorem periodicOrbit_bridge (H₀ : HryniewiczCriterion.R4 → ℝ) :
    let toV : HryniewiczCriterion.R4 → V 1 := fun x k => x (Fin.cast (by norm_num) k)
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    (IsStrictlyStarShapedLevel H ↔ HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) ∧
      (HryniewiczCriterion.IsStrictlyStarShapedLevel H₀ →
        (∀ P : HryniewiczCriterion.PeriodicOrbit H₀, ∃ Q : ReebOrbit H,
          Set.range Q.x = Set.range (fun τ => toV (P.x τ)) ∧
            Q.T = ∫ τ in (0 : ℝ)..P.T, liouville (toV (P.x τ)) (deriv (fun s => toV (P.x s)) τ)) ∧
        ∀ Q : ReebOrbit H, ∃ P : HryniewiczCriterion.PeriodicOrbit H₀,
          Set.range (fun τ => toV (P.x τ)) = Set.range Q.x ∧
            Q.T = ∫ τ in (0 : ℝ)..P.T, liouville (toV (P.x τ)) (deriv (fun s => toV (P.x s)) τ)) := by
  sorry

end FiniteEnergyPlane
