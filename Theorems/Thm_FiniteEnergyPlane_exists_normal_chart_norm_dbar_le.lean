import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `E` be a real vector space of dimension `4`, `J` an almost complex structure on the open set
`O ⊆ E`, and `u`, `v` smooth `J`-holomorphic maps into `O` with `u z₀ = v w₀` and `Dv(w₀)` injective.
Then there are maps `Ψ : ℂ × ℂ → E`, `Ξ : E → ℂ × ℂ` and `R > 0`, `M` with `Ψ(ζ, 0) = v(w₀ + ζ)`,
`Ξ ∘ Ψ = id` near `0` and `Ξ(u z₀) = 0`, such that on `B(z₀, R) ⊆ U` the map `Ξ ∘ u` is smooth,
`Ψ ∘ Ξ ∘ u = u`, `w₀ + (Ξ ∘ u)₁` lies in `W`, and its normal component `g = (Ξ ∘ u)₂ : B(z₀, R) → ℂ`
satisfies `|∂ₛg + i ∂ₜg| ≤ M |g|`. -/
theorem exists_normal_chart_norm_dbar_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 4) (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (U W : Set ℂ) (hU : IsOpen U) (hW : IsOpen W)
    (u v : ℂ → E) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v W)
    (huO : Set.MapsTo u U O) (hvO : Set.MapsTo v W O)
    (huh : JHolomorphic.IsJHolomorphicOn J U u) (hvh : JHolomorphic.IsJHolomorphicOn J W v)
    (z₀ w₀ : ℂ) (hz₀ : z₀ ∈ U) (hw₀ : w₀ ∈ W) (h₀ : u z₀ = v w₀)
    (hvi : Function.Injective (fderiv ℝ v w₀)) :
    ∃ (Ψ : ℂ × ℂ → E) (Ξ : E → ℂ × ℂ) (R M : ℝ), 0 < R ∧
      (∀ ζ, Ψ (ζ, 0) = v (w₀ + ζ)) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), Ξ (Ψ p) = p) ∧
      Ξ (u z₀) = (0, 0) ∧
      ContDiffOn ℝ ∞ (fun z => Ξ (u z)) (ball z₀ R) ∧
      ∀ z ∈ ball z₀ R, z ∈ U ∧ Ψ (Ξ (u z)) = u z ∧ w₀ + (Ξ (u z)).1 ∈ W ∧
        ‖fderiv ℝ (fun z => (Ξ (u z)).2) z 1 +
            Complex.I * fderiv ℝ (fun z => (Ξ (u z)).2) z Complex.I‖ ≤ M * ‖(Ξ (u z)).2‖ := by
  sorry

end FiniteEnergyPlane
