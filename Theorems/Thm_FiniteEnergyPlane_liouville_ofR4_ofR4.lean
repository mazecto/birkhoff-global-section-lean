import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The Liouville forms of `FiniteEnergyPlane` and `HryniewiczCriterion` agree under the coordinate
identification `ofR4`. -/
theorem liouville_ofR4_ofR4 (x v : HryniewiczCriterion.R4) :
    liouville (ofR4 x) (ofR4 v) = HryniewiczCriterion.liouvilleForm x v := by
  sorry

end FiniteEnergyPlane
