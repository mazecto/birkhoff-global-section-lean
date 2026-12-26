import Definitions.Def_CauchyRiemannIndex_Setting
import Definitions.Def_ConleyZehnder_Setting

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- For loops `A`, `B` of symmetric matrices with nondegenerate asymptotic operators, the
block-diagonal loop `A ⋄ B` is a loop of symmetric matrices, its asymptotic operator is
nondegenerate, and `μ_CZ(-J₀ ∂ₜ - A ⋄ B) = μ_CZ(-J₀ ∂ₜ - A) + μ_CZ(-J₀ ∂ₜ - B)`. -/
theorem asymptoticCZIndex_diamond {m₁ m₂ : ℕ} (A : ℝ → Mat m₁) (B : ℝ → Mat m₂)
    (hA : IsSymLoop A) (hB : IsSymLoop B) (hnA : IsNondegenerate A) (hnB : IsNondegenerate B) :
    IsSymLoop (fun t => ConleyZehnder.diamond (A t) (B t)) ∧
      IsNondegenerate (fun t => ConleyZehnder.diamond (A t) (B t)) ∧
      asymptoticCZIndex (fun t => ConleyZehnder.diamond (A t) (B t)) =
        asymptoticCZIndex A + asymptoticCZIndex B := by
  sorry

end CauchyRiemannIndex
