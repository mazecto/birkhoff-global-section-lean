import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `J` be a smooth almost complex structure on `O ⊆ E` and `u τ` a family of maps that are
`J`-holomorphic on `Ω ⊆ ℂ` for `τ` near `τ₀`, with `u τ₀` taking values in `O` on `Ω`. If at every point of `Ω`
the family has `τ`-derivative `ξ` at `τ₀`, `ξ` is differentiable, and the `z`-derivative of `u τ` has
`τ`-derivative `Dξ` at `τ₀`, then `z ↦ (u τ₀ z, ξ z)` is holomorphic on `Ω` for the tangent structure
`J^T(x, y)(a, b) = (J(x) a, J(x) b + DJ(x)[y] a)`. -/
theorem isJHolomorphicOn_tangent_of_family {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (Ω : Set ℂ) (u : ℝ × ℂ → E) (ξ : ℂ → E) (τ₀ : ℝ)
    (hhol : ∀ᶠ τ in 𝓝 τ₀, JHolomorphic.IsJHolomorphicOn J Ω (fun z => u (τ, z)))
    (hmaps : ∀ z ∈ Ω, u (τ₀, z) ∈ O) (hξ : ∀ z ∈ Ω, DifferentiableAt ℝ ξ z)
    (hder : ∀ z ∈ Ω, HasDerivAt (fun τ => u (τ, z)) (ξ z) τ₀)
    (hder' : ∀ z ∈ Ω, HasDerivAt (fun τ => fderiv ℝ (fun z => u (τ, z)) z) (fderiv ℝ ξ z) τ₀) :
    JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      Ω (fun z => (u (τ₀, z), ξ z)) := by
  sorry

end FiniteEnergyPlane
