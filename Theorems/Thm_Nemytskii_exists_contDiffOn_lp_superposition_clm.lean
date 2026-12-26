import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **`C¹` superposition operators into `L⁴` with an operator-valued coefficient.** Let `μ` be a
measure on a separable metric space `α`, carried by an open set `Ω`. Let `ι` be a linear map from a
normed space `Y` to functions `α → E`, continuous on `Ω`, with `sup_Ω ‖ι y‖ ≤ C ‖y‖`, let
`ε > 0` be such that `‖ι y‖ < c` on `Ω` for `‖y‖ < ε`, and let `κ : Y → L⁴(μ; E')` be a
continuous linear map. Let `G : Λ → α → E → (E' →L[ℝ] F')` (normed `Λ`) be continuous in `(z, a)`
on `Ω × B(0, c)` and `C²` in `(p, a)` on `B(p₀, r) × B(0, c)`, with derivatives of orders
`0, 1, 2` bounded by `K` uniformly in `z ∈ Ω`. Then `(p, y) ↦ [z ↦ G p z (ι y z) (κ y z)]` is a
well-defined `C¹` map into `L⁴(μ; F')` on `B(p₀, r) × B(0, ε)`. -/
theorem exists_contDiffOn_lp_superposition_clm
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α)
    (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {Λ Y E E' F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖) (κ : Y →L[ℝ] Lp E' 4 μ)
    (G : Λ → α → E → (E' →L[ℝ] F')) (p₀ : Λ) (r c K ε : ℝ) (hε : 0 < ε)
    (hεc : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ‖ι y z‖ < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => G p w.1 w.2) (Ω ×ˢ ball (0 : E) c))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 2 (fun w : Λ × E => G w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c))
    (hbd : ∀ k : ℕ, k ≤ 2 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => G w.1 z w.2) w‖ ≤ K) :
    ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ, T w z = G w.1 z (ι w.2 z) (κ w.2 z) := by
  sorry

end Nemytskii
