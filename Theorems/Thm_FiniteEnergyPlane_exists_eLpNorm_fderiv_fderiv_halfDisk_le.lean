import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Uniform `L^p` bounds on second derivatives up to a totally real boundary, `p > 2`. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a
finite-dimensional real vector space `E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for
every `x ∈ O ∩ L`. For `ρ > 0` put `D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and `D₀ = {|z| < ρ, Im z > 0}`. Let
`u_ν`, for `ν ≥ N₀`, be `C^∞` on `D⁺_ρ` and `J_ν`-holomorphic on `D₀`, with values in a fixed compact
`K₀ ⊆ O`, with `u_ν(z) ∈ L` for real `z`, and with `‖Du_ν‖_{L^p(D₀)}` bounded uniformly in `ν`.
Then for every `r < ρ` there is `N` such that `‖D²u_ν‖_{L^p}` over `{|z| < r, Im z > 0}` is bounded
uniformly in `ν ≥ N`. -/
theorem exists_eLpNorm_fderiv_fderiv_halfDisk_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) D) →
    (∀ ν ≥ N₀, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν ≥ N₀, Set.MapsTo (u ν) D K₀) → (∀ ν ≥ N₀, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ≥0, ∀ ν ≥ N₀,
      eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C) →
    ∀ r < ρ, ∃ N : ℕ, ∃ C : ℝ≥0, ∀ ν ≥ N,
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) ≤ C := by
  sorry

end FiniteEnergyPlane
