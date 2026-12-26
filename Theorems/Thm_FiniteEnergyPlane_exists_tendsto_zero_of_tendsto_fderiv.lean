import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped NNReal

/-- Let `E` be a real Banach space and `f : E → F` have a strict Fréchet derivative at `p` that is
a continuous linear isomorphism `L : E ≃L[ℝ] F`, with `f p = 0`. Let `hₖ : E → F` be differentiable
on a ball `B(p, δ₀)` with `hₖ p → 0` and `fderiv hₖ → 0` uniformly on that ball. Then there is
`δ > 0` such that `f + hₖ` is injective on `B(p, δ)` for all large `k`, and there are points
`xₖ → p` with `f xₖ + hₖ xₖ = 0` for all large `k`. -/
theorem exists_tendsto_zero_of_tendsto_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E ≃L[ℝ] F} {p : E} (hf : HasStrictFDerivAt f (L : E →L[ℝ] F) p)
    (hp : f p = 0) {h : ℕ → E → F} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hd : ∀ k, ∀ x ∈ ball p δ₀, DifferentiableAt ℝ (h k) x)
    (h0 : Tendsto (fun k => h k p) atTop (𝓝 0))
    (hD : TendstoUniformlyOn (fun k x => fderiv ℝ (h k) x) 0 atTop (ball p δ₀)) :
    ∃ δ > 0, (∀ᶠ k in atTop, InjOn (fun x => f x + h k x) (ball p δ)) ∧
      ∃ x : ℕ → E, Tendsto x atTop (𝓝 p) ∧ ∀ᶠ k in atTop, f (x k) + h k (x k) = 0 := by
  sorry

end FiniteEnergyPlane
