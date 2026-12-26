import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Two paths in `SP(n)` with the same Conley–Zehnder index are joined by a continuous family
of paths in `SP(n)`. -/
theorem symplecticPath_family_of_czIndex_eq (n : ℕ) (ψ₀ ψ₁ : C(unitInterval, Mat n))
    (hs₀ : ∀ t, IsSymplectic (ψ₀ t)) (h0₀ : ψ₀ 0 = 1) (h1₀ : (1 - ψ₀ 1).det ≠ 0)
    (hs₁ : ∀ t, IsSymplectic (ψ₁ t)) (h0₁ : ψ₁ 0 = 1) (h1₁ : (1 - ψ₁ 1).det ≠ 0)
    (h : czIndex ψ₀ = czIndex ψ₁) :
    ∃ G : C(unitInterval × unitInterval, Mat n), (∀ t, G (0, t) = ψ₀ t) ∧
      (∀ t, G (1, t) = ψ₁ t) ∧ (∀ s t, IsSymplectic (G (s, t))) ∧ (∀ s, G (s, 0) = 1) ∧
      ∀ s, (1 - G (s, 1)).det ≠ 0 := by
  sorry

end CauchyRiemannIndex
