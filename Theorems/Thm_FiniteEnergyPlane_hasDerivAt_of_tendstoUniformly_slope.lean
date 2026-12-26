import Mathlib

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `g : ℝ → E` be continuous, `α_j ≠ 0` with `α_j → 0`, and suppose the difference quotients
`(g (· + α_j) - g) / α_j` converge uniformly on `ℝ` to `h`. Then `g` has derivative `h β` at every `β`. -/
theorem hasDerivAt_of_tendstoUniformly_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g h : ℝ → E) (hg : Continuous g) (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0)
    (hα : Tendsto α atTop (𝓝 0))
    (hq : TendstoUniformly (fun j β => (α j)⁻¹ • (g (β + α j) - g β)) h atTop) :
    ∀ β, HasDerivAt g (h β) β := by
  sorry

end FiniteEnergyPlane
