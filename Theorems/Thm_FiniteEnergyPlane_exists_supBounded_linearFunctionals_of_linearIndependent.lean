import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace FiniteEnergyPlane

/-- Let `E` be a real normed space, `S` a set and `f₀, …, f₃ : α → E` maps such that `f₀, f₁, f₂`
are linearly independent over `ℝ` as maps on `S`. Then there are four real linear functionals
`ℓ₀, …, ℓ₃` on maps `α → E`, bounded by `C` times the supremum norm on `S`, such that the `3 × 3` matrix
`ℓᵢ fⱼ` (`i, j < 3`) is invertible and such that a real linear combination of `f₀, …, f₃` on which all
four functionals vanish vanishes on `S`. -/
theorem exists_supBounded_linearFunctionals_of_linearIndependent {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set α) (f : Fin 4 → α → E)
    (hf : ∀ a : Fin 3 → ℝ, (∀ z ∈ S, ∑ j, a j • f (Fin.castSucc j) z = 0) → a = 0) :
    ∃ (C : ℝ) (ℓ : Fin 4 → (α → E) →ₗ[ℝ] ℝ),
      (∀ i (h : α → E) (b : ℝ), (∀ z ∈ S, ‖h z‖ ≤ b) → |ℓ i h| ≤ C * b) ∧
      (Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (f (Fin.castSucc j))).det ≠ 0 ∧
      ∀ a : Fin 4 → ℝ, (∀ i, ℓ i (∑ j, a j • f j) = 0) → ∀ z ∈ S, ∑ j, a j • f j z = 0 := by
  sorry

end FiniteEnergyPlane
