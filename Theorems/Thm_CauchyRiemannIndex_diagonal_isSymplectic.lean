import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- A diagonal matrix `diag(d)` on `ℝ²ⁿ` whose entries at `q_k` and `p_k` multiply to `1` for
every `k` is symplectic. -/
theorem diagonal_isSymplectic {n : ℕ} (d : Fin n ⊕ Fin n → ℝ)
    (hd : ∀ k, d (Sum.inl k) * d (Sum.inr k) = 1) : IsSymplectic (Matrix.diagonal d) := by sorry

end CauchyRiemannIndex
