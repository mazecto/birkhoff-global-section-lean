import Definitions.Def_CauchyRiemannIndex_Setting
import Definitions.Def_ConleyZehnder_Setting

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- The Fredholm index of the Cauchy–Riemann operator `∂ₛ + J₀ ∂ₜ + S₁ ⋄ S₂` with block-diagonal
coefficient `S₁ ⋄ S₂` (the splitting `ℝ^{2(m₁+m₂)} = ℝ^{2m₁} ⊕ ℝ^{2m₂}` of `ConleyZehnder.diamond`) is the
sum of the indices of `∂ₛ + J₀ ∂ₜ + S₁` and `∂ₛ + J₀ ∂ₜ + S₂`, when both are Fredholm on
`W^{1,p} → L^p`. -/
theorem crIndex_diamond {m₁ m₂ : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (S₁ : ℝ × ℝ → Mat m₁)
    (S₂ : ℝ × ℝ → Mat m₂) (h₁ : IsFredholmCR p S₁) (h₂ : IsFredholmCR p S₂) :
    crIndex p (fun x => ConleyZehnder.diamond (S₁ x) (S₂ x)) = crIndex p S₁ + crIndex p S₂ := by
  sorry

end CauchyRiemannIndex
