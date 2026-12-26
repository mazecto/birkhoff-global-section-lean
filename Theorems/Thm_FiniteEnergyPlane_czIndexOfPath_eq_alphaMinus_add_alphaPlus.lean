import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer–Wysocki–Zehnder (GAFA 1995, Theorem 3.10); Wendl, Theorem 3.7.2: for a nondegenerate
periodic Reeb orbit `Q` on `S ⊂ ℝ⁴`, the numbers `α⁻(Q)` and `α⁺(Q)` (windings of the asymptotic
operator's eigenvectors in the global frame) exist, the parity `p = α⁺ - α⁻` is `0` or `1`, and
the Conley–Zehnder index of the corresponding periodic orbit `P` in `HryniewiczCriterion` is
`μ_CZ = 2α⁻ + p = α⁻ + α⁺`. The orbits `P` and `Q` correspond by image and action, as in
`isNondegenerate_bridge`. -/
theorem czIndexOfPath_eq_alphaMinus_add_alphaPlus (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) :
    let toV : HryniewiczCriterion.R4 → V 1 := fun x k => x (Fin.cast (by norm_num) k)
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J →
    ∀ (P : HryniewiczCriterion.PeriodicOrbit H₀) (Q : ReebOrbit H),
      Set.range Q.x = Set.range (fun τ => toV (P.x τ)) →
      Q.T = ∫ τ in (0 : ℝ)..P.T, liouville (toV (P.x τ)) (deriv (fun s => toV (P.x s)) τ) →
      Q.IsNondegenerate →
      ∃ a b : ℤ, IsAlphaMinus J Q a ∧ IsAlphaPlus J Q b ∧ (b = a ∨ b = a + 1) ∧
        ∀ Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4),
          HryniewiczCriterion.IsLinearizedFlow H₀ P.x Y →
          HryniewiczCriterion.czIndexOfPath (HryniewiczCriterion.linearizedXiPath H₀ P Y) =
            a + b := by
  sorry

end FiniteEnergyPlane
