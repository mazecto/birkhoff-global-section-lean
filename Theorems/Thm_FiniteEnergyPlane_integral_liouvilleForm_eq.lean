import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_FiniteEnergyPlane_liouville_ofR4_ofR4
import Mathlib.Analysis.Calculus.Deriv.Prod

section




namespace FiniteEnergyPlane

private theorem integral_liouvilleForm_eq_aux (H₀ : HryniewiczCriterion.R4 → ℝ)
    (R : HryniewiczCriterion.PeriodicOrbit H₀) :
    (∫ t in (0 : ℝ)..R.T, HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t)) =
      ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hd := R.trajectory.1 t
  have hd' : HasDerivAt (fun s => ofR4 (R.x s)) (ofR4 (deriv R.x t)) t := by
    rw [hd.deriv]
    exact hasDerivAt_pi.2 fun k => (hasDerivAt_pi.1 hd) (Fin.cast (by norm_num) k)
  change HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t) =
    liouville (ofR4 (R.x t)) (deriv (fun s => ofR4 (R.x s)) t)
  rw [hd'.deriv, liouville_ofR4_ofR4]

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (H₀ : HryniewiczCriterion.R4 → ℝ)
    (R : HryniewiczCriterion.PeriodicOrbit H₀) :
    (∫ t in (0 : ℝ)..R.T, HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t)) =
      ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) :=
  integral_liouvilleForm_eq_aux H₀ R

end

namespace FiniteEnergyPlane

/-- The action of a periodic orbit `R` of `HryniewiczCriterion` is the same whether computed with
`HryniewiczCriterion.liouvilleForm` or, after the identification `ofR4`, with the Liouville form of
`FiniteEnergyPlane`. -/
theorem integral_liouvilleForm_eq (H₀ : HryniewiczCriterion.R4 → ℝ)
    (R : HryniewiczCriterion.PeriodicOrbit H₀) :
    (∫ t in (0 : ℝ)..R.T, HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t)) =
      ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) := by
  first
  | exact _root_.solution H₀ R
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
