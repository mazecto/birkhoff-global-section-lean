import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Proposition 4.6 (p. 70), case `k = 1`: let `D_S` be asymptotic to loops `S±` of
symmetric matrices and `1 < p < ∞`. If `η ∈ L^p` satisfies `D_S η = f` weakly for some
`f ∈ L^p`, i.e. `∫ ⟨D_S^* φ, η⟩ = ∫ ⟨φ, f⟩` for every test section `φ`, where
`D_S^* φ = -∂ₛφ + J₀ ∂ₜφ + S(s, t)ᵀ φ` is the formal adjoint, then `η ∈ W^{1,p}` and
`D_S η = f`. -/
theorem memW1p_of_weak_solution (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤)
    (Splus Sminus : ℝ → Mat n) (hSplus : IsSymLoop Splus) (hSminus : IsSymLoop Sminus)
    (S : ℝ × ℝ → Mat n) (hS : IsAsymptoticTo S Splus Sminus) (η f : LpCyl n p)
    (hweak : ∀ φ : ℝ × ℝ → Vec n, IsTestSection φ →
      ∫ x, inner ℝ (-partialS φ x + Matrix.toEuclideanLin (J₀ n) (partialT φ x) +
          Matrix.toEuclideanLin (S x)ᵀ (φ x)) (η x) ∂cylMeasure =
        ∫ x, inner ℝ (φ x) (f x) ∂cylMeasure) :
    ∃ w ∈ W1p p n, w.1 = η ∧ crApply S w =ᵐ[cylMeasure] (f : ℝ × ℝ → Vec n) := by
  sorry

end CauchyRiemannIndex
