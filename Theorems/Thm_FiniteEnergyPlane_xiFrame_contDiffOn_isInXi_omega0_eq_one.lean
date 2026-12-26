import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Hryniewicz's global frame `Z₁, Z₂` of `ξ` (`HryniewiczCriterion.xiFrame1/2` of `H ∘ ofR4`),
read on `V 1`. On the open set `{y | dH(y) y > 0}`, which contains `S` when `S` is strictly
star-shaped, both vectors depend smoothly on `y`, lie in `ξ_y = ker λ₀(y) ∩ ker dH(y)`, and satisfy
`ω₀(Z₁, Z₂) = 1`. -/
theorem xiFrame_contDiffOn_isInXi_omega0_eq_one (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiffOn ℝ ∞
      (fun y => ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y)))
      {y | 0 < fderiv ℝ H y y} ∧
    ContDiffOn ℝ ∞
      (fun y => ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y)))
      {y | 0 < fderiv ℝ H y y} ∧
    ∀ y : V 1, 0 < fderiv ℝ H y y →
      IsInXi H y (ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y))) ∧
      IsInXi H y (ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y))) ∧
      omega0 (ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y)))
        (ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y))) = 1 := by
  sorry

end FiniteEnergyPlane
