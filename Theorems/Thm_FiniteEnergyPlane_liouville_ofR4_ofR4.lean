import Definitions.Def_FiniteEnergyPlane_Winding

section




namespace FiniteEnergyPlane

private theorem liouville_ofR4_ofR4_aux (x v : HryniewiczCriterion.R4) :
    liouville (ofR4 x) (ofR4 v) = HryniewiczCriterion.liouvilleForm x v := by
  change (∑ k : Fin 4, (j0 (n := 1) (ofR4 x) : Fin 4 → ℝ) k * (ofR4 v : Fin 4 → ℝ) k) / 2 = _
  rw [Fin.sum_univ_four]
  simp [j0, ofR4, HryniewiczCriterion.liouvilleForm]
  ring

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (x v : HryniewiczCriterion.R4) :
    liouville (ofR4 x) (ofR4 v) = HryniewiczCriterion.liouvilleForm x v :=
  liouville_ofR4_ofR4_aux x v

end

namespace FiniteEnergyPlane

/-- The Liouville forms of `FiniteEnergyPlane` and `HryniewiczCriterion` agree under the coordinate
identification `ofR4`. -/
theorem liouville_ofR4_ofR4 (x v : HryniewiczCriterion.R4) :
    liouville (ofR4 x) (ofR4 v) = HryniewiczCriterion.liouvilleForm x v := by
  first
  | exact _root_.solution x v
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
