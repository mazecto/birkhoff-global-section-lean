import Definitions.Def_CauchyRiemannIndex_Setting
import Definitions.Def_ConleyZehnder_Setting

namespace CauchyRiemannIndex

open Matrix

/-- The block-diagonal sum `A ⋄ B` of symplectic matrices is symplectic. -/
theorem diamond_isSymplectic {n' n'' : ℕ} (A : Mat n') (B : Mat n'') (hA : IsSymplectic A)
    (hB : IsSymplectic B) : IsSymplectic (ConleyZehnder.diamond A B) := by sorry

end CauchyRiemannIndex
