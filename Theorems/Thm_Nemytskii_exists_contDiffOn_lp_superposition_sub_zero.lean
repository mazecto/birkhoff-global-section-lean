import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **`C¹` superposition operators into `L⁴`, normalized at `a = 0`.** Let `μ` be a measure on a
separable metric space `α`, carried by an open set `Ω`. Let `ι` be a linear map from a normed
space `Y` to functions `α → E`, continuous on `Ω`, with `sup_Ω ‖ι y‖ ≤ C ‖y‖` and
`‖ι y‖_{L⁴(μ)} ≤ C ‖y‖`, and let `ε > 0` be such that `‖ι y‖ < c` on `Ω` for `‖y‖ < ε`.
Let `G : Λ → α → E → F'` (normed `Λ`) be continuous in `(z, a)` on `Ω × B(0, c)` and `C³` in
`(p, a)` on `B(p₀, r) × B(0, c)`, with derivatives of orders `1, 2, 3` bounded by `K` uniformly
in `z ∈ Ω`. Then `(p, y) ↦ [z ↦ G p z (ι y z) - G p z 0] ∈ L⁴(μ; F')` is well defined and `C¹`
on `B(p₀, r) × B(0, ε)`. -/
theorem exists_contDiffOn_lp_superposition_sub_zero
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α)
    (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {Λ Y E F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖)
    (hιL : ∀ y, eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (C * ‖y‖))
    (G : Λ → α → E → F') (p₀ : Λ) (r c K ε : ℝ) (hε : 0 < ε)
    (hεc : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ‖ι y z‖ < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => G p w.1 w.2) (Ω ×ˢ ball (0 : E) c))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 3 (fun w : Λ × E => G w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c))
    (hbd : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => G w.1 z w.2) w‖ ≤ K) :
    ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ, T w z = G w.1 z (ι w.2 z) - G w.1 z 0 := by
  sorry

end Nemytskii
