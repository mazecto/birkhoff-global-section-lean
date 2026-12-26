import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A continuous linear map `T : X → Y` has a finite-dimensional kernel when `X` lies in the
closure of a set `A ⊆ X` such that every sequence in `A` of norm at most `2` whose images tend to
`0` has a subsequence converging to a point of `A` in the kernel. -/
theorem finiteDimensional_ker_of_approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Submodule ℝ E) (Y : Submodule ℝ F)
    (T : X →L[ℝ] Y) (A : Set E) (hA : A ⊆ X) (hXA : (X : Set E) ⊆ closure A)
    (hcomp : ∀ a : ℕ → E, ∀ ha : ∀ n, a n ∈ A, (∀ n, ‖a n‖ ≤ 2) →
      Tendsto (fun n => ‖(T ⟨a n, hA (ha n)⟩ : F)‖) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : E, ∃ hb : b ∈ A, (T ⟨b, hA hb⟩ : F) = 0 ∧
        Tendsto (fun n => ‖a (φ n) - b‖) atTop (𝓝 0)) :
    FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] Y)) := by
  sorry

end FiniteEnergyPlane
