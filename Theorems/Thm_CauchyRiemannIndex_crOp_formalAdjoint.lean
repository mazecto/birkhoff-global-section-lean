import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- The formal adjoint of `D_S = ∂ₛ + J₀ ∂ₜ + S(s, t)` on the cylinder `ℝ × S¹` is
`-∂ₛ + J₀ ∂ₜ + S(s, t)ᵀ`: for a continuous `S` and test sections `u`, `v`,
`∫ ⟨D_S u, v⟩ = ∫ ⟨u, -∂ₛv + J₀ ∂ₜv + Sᵀ v⟩` over `ℝ × [0, 1)`. -/
theorem crOp_formalAdjoint (n : ℕ) (S : ℝ × ℝ → Mat n) (hS : Continuous S)
    (u v : ℝ × ℝ → Vec n) (hu : IsTestSection u) (hv : IsTestSection v) :
    ∫ x, inner ℝ (crOp S u x) (v x) ∂cylMeasure =
      ∫ x, inner ℝ (u x) (-partialS v x + Matrix.toEuclideanLin (J₀ n) (partialT v x) +
        Matrix.toEuclideanLin (S x)ᵀ (v x)) ∂cylMeasure := by
  sorry

end CauchyRiemannIndex
