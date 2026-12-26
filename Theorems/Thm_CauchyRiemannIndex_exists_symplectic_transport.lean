import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- Near the diagonal of `(ℝ²ⁿ ∖ {0})²` there is a continuous choice `τ(u, v)` of a symplectic
matrix sending `u` to `v`, with `τ(u, u) = Id`. -/
theorem exists_symplectic_transport (n : ℕ) :
    ∃ U : Set ((Fin n ⊕ Fin n → ℝ) × (Fin n ⊕ Fin n → ℝ)), IsOpen U ∧
      (∀ u, u ≠ 0 → (u, u) ∈ U) ∧
      ∃ τ : (Fin n ⊕ Fin n → ℝ) × (Fin n ⊕ Fin n → ℝ) → Mat n, ContinuousOn τ U ∧
        ∀ p ∈ U, IsSymplectic (τ p) ∧ τ p *ᵥ p.1 = p.2 ∧ (p.1 = p.2 → τ p = 1) := by sorry

end CauchyRiemannIndex
