import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- For a path `ψ` of symplectic matrices with `ψ(0) = Id` and `1` not an eigenvalue of `ψ(1)`,
every Conley–Zehnder value `k` of `ψ` is its Conley–Zehnder index: `czIndex ψ = k`. -/
theorem czIndex_eq_of_isCZValue {n : ℕ} (ψ : C(unitInterval, Mat n))
    (hsymp : ∀ t, IsSymplectic (ψ t)) (h0 : ψ 0 = 1) (h1 : (1 - ψ 1).det ≠ 0) (k : ℤ)
    (hk : IsCZValue ψ k) : czIndex ψ = k := by
  sorry

end CauchyRiemannIndex
