import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `J₀` be a compatible complex structure on `ξ` and `K` a smooth field which on `ξ_x`, `x ∈ S`,
is an involution anticommuting with `J₀` and skew for `ω₀`. Then for all smooth functions
`b₁, b₂`, the field `J₀ (√(1 + b₁² + b₂²) - b₁ K - b₂ J₀ K)` is again a compatible complex structure
on `ξ`. -/
theorem isCompatibleXiStructure_xiDeformation (H : V 1 → ℝ) (J₀ K : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (hKs : ContDiff ℝ ∞ K)
    (hK : ∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K x v) ∧ K x (K x v) = v ∧ K x (J₀ x v) = -(J₀ x (K x v)) ∧
        omega0 (K x v) w = -omega0 v (K x w))
    (b₁ b₂ : V 1 → ℝ) (hb₁ : ContDiff ℝ ∞ b₁) (hb₂ : ContDiff ℝ ∞ b₂) :
    IsCompatibleXiStructure H (fun x => J₀ x ∘L
      (Real.sqrt (1 + b₁ x ^ 2 + b₂ x ^ 2) • ContinuousLinearMap.id ℝ (V 1) -
        (b₁ x • K x + b₂ x • (J₀ x ∘L K x)))) := by
  sorry

end FiniteEnergyPlane
