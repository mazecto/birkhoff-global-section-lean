import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Dominated `C²` families are `C¹` into `Lq`.** Let `f : Λ → α → F` (normed `Λ`, `F`) be such
that each `f p`, `p ∈ B(p₀, r)`, is a.e. strongly measurable, and for a.e. `z` the map
`p ↦ f p z` is `C²` on `B(p₀, r)` with its value and first two derivatives bounded there by
`g z`, where `g ∈ Lq(μ)`, `1 ≤ q`. Then every `f p`, `p ∈ B(p₀, r)`, lies in `Lq(μ)`, and some
`T : Λ → Lq(μ; F)` is `C¹` on `B(p₀, r)` with `T p = f p` a.e. for `p ∈ B(p₀, r)`. -/
theorem exists_contDiffOn_lp_of_dominated {α : Type} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {Λ F : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Λ → α → F) (p₀ : Λ) (r : ℝ) (g : α → ℝ)
    (hg : MemLp g q μ) (hmeas : ∀ p ∈ ball p₀ r, AEStronglyMeasurable (f p) μ)
    (hsmooth : ∀ᵐ z ∂μ, ContDiffOn ℝ 2 (fun p => f p z) (ball p₀ r))
    (hbd : ∀ᵐ z ∂μ, ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun p => f p z) p‖ ≤ g z) :
    (∀ p ∈ ball p₀ r, MemLp (f p) q μ) ∧
      ∃ T : Λ → Lp F q μ, ContDiffOn ℝ 1 T (ball p₀ r) ∧ ∀ p ∈ ball p₀ r, T p =ᵐ[μ] f p := by
  sorry

end Nemytskii
