import Definitions.Def_DbarRegularity_Setting

namespace DbarRegularity

open MeasureTheory Filter Topology

/-- Lebesgue differentiation along closed cubes: for a locally integrable `f` on `ℝ^d`, at almost
every `x` the averages of `f` over closed cubes `∏ᵢ [aᵢ, aᵢ + s]` that contain `x` converge to
`f x` as the side length `s` tends to `0⁺`. -/
theorem ae_tendsto_average_closedCube {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, ∀ {ι : Type*} {l : Filter ι} (a : ι → EuclideanSpace ℝ (Fin d)) (s : ι → ℝ),
      Tendsto s l (𝓝[>] 0) → (∀ᶠ j in l, x ∈ closedCube (a j) (s j)) →
      Tendsto (fun j => ⨍ y in closedCube (a j) (s j), f y) l (𝓝 (f x)) := by sorry

end DbarRegularity
