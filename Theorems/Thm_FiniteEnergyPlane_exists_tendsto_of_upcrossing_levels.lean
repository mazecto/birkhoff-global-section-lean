import Mathlib

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `α` be differentiable on `[s₀, ∞)` with derivative `α'`. Suppose that for every `δ > 0`
there is `S` such that every interval `[a, a + δ]` contains a level `λ` with `α' s > 0` whenever
`s ≥ S` and `α s = λ`, and that `α s < μ` for arbitrarily large `s` whenever `μ > δ₀`.
Then `α(s)` converges as `s → ∞` to a limit `μ ≤ δ₀`. -/
theorem exists_tendsto_of_upcrossing_levels (α α' : ℝ → ℝ) (s₀ δ₀ : ℝ)
    (hd : ∀ s ≥ s₀, HasDerivAt α (α' s) s)
    (hlev : ∀ δ > 0, ∃ S : ℝ, ∀ a : ℝ, ∃ l ∈ Set.Icc a (a + δ), ∀ s ≥ S, α s = l → 0 < α' s)
    (hup : ∀ μ > δ₀, ∃ᶠ s in atTop, α s < μ) :
    ∃ μ : ℝ, μ ≤ δ₀ ∧ Tendsto α atTop (𝓝 μ) := by
  sorry

end FiniteEnergyPlane
