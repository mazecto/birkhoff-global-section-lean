import Mathlib

namespace FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff

/-- Let `Ψ` be `C²` on an open set `O` of a finite-dimensional space, `K ⊆ O` compact, and let
`f₀, f` be differentiable on an open set `U` with `f₀(U) ⊆ K`, `Ψ ∘ f₀ = 0` on `U` and `‖Df₀‖ ≤ M`.
If `‖f - f₀‖ ≤ ε` and `‖Df - Df₀‖ ≤ ε` on `U`, then for some `η > 0` and `C`, at every `p ∈ U` with
`ε(p) < η`: `‖Ψ(f p)‖ ≤ C ε(p)` and `‖D(Ψ ∘ f)(p)‖ ≤ C ε(p)`. -/
theorem exists_norm_comp_le_of_comp_eq_zero {X E G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Ψ : E → G) (O : Set E) (hO : IsOpen O) (hΨ : ContDiffOn ℝ 2 Ψ O)
    (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (U : Set X) (hU : IsOpen U) (f f₀ : X → E)
    (hf : DifferentiableOn ℝ f U) (hf₀ : DifferentiableOn ℝ f₀ U)
    (hf₀K : ∀ p ∈ U, f₀ p ∈ K) (hzero : ∀ p ∈ U, Ψ (f₀ p) = 0)
    (M : ℝ) (hM : ∀ p ∈ U, ‖fderiv ℝ f₀ p‖ ≤ M)
    (ε : X → ℝ) (h0 : ∀ p ∈ U, ‖f p - f₀ p‖ ≤ ε p)
    (h1 : ∀ p ∈ U, ‖fderiv ℝ f p - fderiv ℝ f₀ p‖ ≤ ε p) :
    ∃ η > 0, ∃ C : ℝ, ∀ p ∈ U, ε p < η →
      ‖Ψ (f p)‖ ≤ C * ε p ∧ ‖fderiv ℝ (fun q => Ψ (f q)) p‖ ≤ C * ε p := by
  sorry

end FiniteEnergyPlane
