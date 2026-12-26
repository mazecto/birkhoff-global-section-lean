import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **`C¹` superposition operators into `L⁴` of a possibly infinite measure, affine in an `L⁴`
variable.** Let `μ` be a measure on a separable metric space `α`, carried by an open set `Ω`.
Let `ι` be a linear map from a normed space `Y` to functions `α → E`, continuous on `Ω`, with
`sup_Ω ‖ι y‖ ≤ C ‖y‖` and `‖ι y‖_{L⁴(μ)} ≤ C ‖y‖`, and let `κ : Y → L⁴(μ; E')` be a continuous
linear map. Let `F : Λ → α → E → E' → F'` (finite-dimensional `E, E', F'`, normed `Λ`) be, on
`B(p₀, r) × Ω × B(0, c) × E'`: continuous in `(z, a, q)`, `C³` in `(p, a, q)` with `k`-th
derivatives (`k ≤ 3`) bounded by `K (1 + ‖q‖)` uniformly in `z`, and affine in `q`.
Then there is `ε > 0` such that `(p, y) ↦ [z ↦ F p z (ι y z) (κ y z) - F p z 0 0] ∈ L⁴(μ; F')` is
well defined and `C¹` on `B(p₀, r) × B(0, ε)`. -/
theorem exists_contDiffOn_lp_superposition_affine
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α) (hΩ : IsOpen Ω)
    (hμ : μ Ωᶜ = 0)
    {Λ Y E E' F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖)
    (hιL : ∀ y, eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (C * ‖y‖))
    (κ : Y →L[ℝ] Lp E' 4 μ)
    (F : Λ → α → E → E' → F') (p₀ : Λ) (r c K : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E × E' => F p w.1 w.2.1 w.2.2) (Ω ×ˢ (ball (0 : E) c ×ˢ univ)))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 3 (fun w : Λ × E × E' => F w.1 z w.2.1 w.2.2) (ball p₀ r ×ˢ (ball (0 : E) c ×ˢ univ)))
    (haff : ∀ p ∈ ball p₀ r, ∀ z ∈ Ω, ∀ a ∈ ball (0 : E) c, ∀ q q' : E',
      F p z a (q + q') = F p z a q + F p z a q' - F p z a 0)
    (hbd : ∀ k ≤ 3, ∀ z ∈ Ω, ∀ p ∈ ball p₀ r, ∀ a ∈ ball (0 : E) c, ∀ q : E',
      ‖iteratedFDeriv ℝ k (fun w : Λ × E × E' => F w.1 z w.2.1 w.2.2) (p, a, q)‖ ≤
        K * (1 + ‖q‖)) :
    ∃ ε > 0, ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ,
        T w z = F w.1 z (ι w.2 z) (κ w.2 z) - F w.1 z 0 0 := by
  sorry

end Nemytskii
