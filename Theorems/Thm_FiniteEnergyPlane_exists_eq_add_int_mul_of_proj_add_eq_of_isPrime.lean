import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff Real

/-- The tube map `(τ, h) ↦ proj (x(τ) + h)`, `h ∈ ξ_{x(τ)}`, around a prime periodic Reeb orbit
`P = (x, T)` on a strictly star-shaped level is injective modulo the period for small `h`: there
is `ρ > 0` such that `proj (x(τ₁) + h₁) = proj (x(τ₂) + h₂)` with `h_i ∈ ξ_{x(τ_i)}` and
`‖h₁‖, ‖h₂‖ ≤ ρ` forces `τ₁ = τ₂ + jT` for some integer `j` and `h₁ = h₂`. -/
theorem exists_eq_add_int_mul_of_proj_add_eq_of_isPrime {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsPrime) :
    ∃ ρ > 0, ∀ (τ₁ τ₂ : ℝ) (h₁ h₂ : V n), IsInXi H (P.x τ₁) h₁ → IsInXi H (P.x τ₂) h₂ →
      ‖h₁‖ ≤ ρ → ‖h₂‖ ≤ ρ → proj H (P.x τ₁ + h₁) = proj H (P.x τ₂ + h₂) →
      ∃ j : ℤ, τ₁ = τ₂ + j * P.T ∧ h₁ = h₂ := by
  sorry

end FiniteEnergyPlane
