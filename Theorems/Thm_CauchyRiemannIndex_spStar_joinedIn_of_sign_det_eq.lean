import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Data.Real.Sign

namespace CauchyRiemannIndex

open Matrix

/-- Two symplectic matrices without eigenvalue `1` whose values of `det(1 - ·)` have the same
sign lie in the same path component of `Sp*`. -/
theorem spStar_joinedIn_of_sign_det_eq (n : ℕ) (A B : Mat n) (hA : A ∈ SpStar n)
    (hB : B ∈ SpStar n) (h : Real.sign (1 - A).det = Real.sign (1 - B).det) :
    JoinedIn (SpStar n) A B := by
  sorry

end CauchyRiemannIndex
