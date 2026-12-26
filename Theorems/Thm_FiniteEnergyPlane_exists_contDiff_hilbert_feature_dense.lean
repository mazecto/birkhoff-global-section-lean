import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- There is a separable real Hilbert space `Λ` and a smooth map `F : ℝ^ι → Λ` such that the
functions `y ↦ ⟪q, F y⟫`, `q ∈ Λ`, approximate every continuous function uniformly on every compact
set. -/
theorem exists_contDiff_hilbert_feature_dense (ι : Type) [Fintype ι] :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : InnerProductSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (F : (ι → ℝ) → Λ), ContDiff ℝ ∞ F ∧
      ∀ K : Set (ι → ℝ), IsCompact K → ∀ f : (ι → ℝ) → ℝ, ContinuousOn f K → ∀ ε : ℝ, 0 < ε →
        ∃ q : Λ, ∀ y ∈ K, |inner ℝ q (F y) - f y| ≤ ε := by
  sorry

end FiniteEnergyPlane
