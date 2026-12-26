import Definitions.Def_CauchyRiemannIndex_Setting
import Definitions.Def_ConleyZehnder_Setting

namespace CauchyRiemannIndex

open Matrix

/-- If the block-diagonal sum `A ⋄ B` is symplectic, then so is its first block `A`. -/
theorem isSymplectic_left_of_diamond {n' n'' : ℕ} (A : Mat n') (B : Mat n'')
    (h : IsSymplectic (ConleyZehnder.diamond A B)) : IsSymplectic A := by sorry

end CauchyRiemannIndex
