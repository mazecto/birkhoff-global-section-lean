import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Uniform `L^p` bound on second derivatives on small upper half-balls centred on the real axis,
for a tail of a sequence of `J_ν`-holomorphic half-disks with totally real boundary, `p > 2`. Let
`J_ν → J` in `C^∞_loc(O)` (almost complex structures), `L ⊆ E` with `E = L ⊕ J(x)L` for `x ∈ O ∩ L`,
`K₀ ⊆ O` compact, and for `ν ≥ N₀` let `u_ν` be `C^∞` on `D = {‖z‖ < ρ, Im z ≥ 0}`,
`J_ν`-holomorphic on `D₀ = {‖z‖ < ρ, Im z > 0}`, with values in `K₀`, `u_ν(x) ∈ L` on the real
axis and `‖Du_ν‖_{L^p(D₀)}` bounded uniformly. Then for every `r < ρ` there are `N₁`, `rr > 0` and
`Cl` with `‖D²u_ν‖_{L^p(B(x₀, rr/2) ∩ {Im z > 0})} ≤ Cl` for all `ν ≥ N₁` and all real `x₀` with
`|x₀| ≤ r`. -/
theorem exists_eLpNorm_fderiv_fderiv_halfBall_le_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ)
    (hu : ∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hhol : ∀ ν ≥ N₀,
      JHolomorphic.IsJHolomorphicOn (Jν ν) {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} (u ν))
    (hmaps : ∀ ν ≥ N₀, Set.MapsTo (u ν) {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} K₀)
    (huL : ∀ ν ≥ N₀, ∀ z ∈ {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im}, z.im = 0 → u ν z ∈ L)
    (hbd : ∃ C : ℝ≥0, ∀ ν ≥ N₀, eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) ≤ C)
    (r : ℝ) (hrρ : r < ρ) :
    ∃ N₁ : ℕ, ∃ rr : ℝ, 0 < rr ∧ ∃ Cl : ℝ, ∀ ν, N₁ ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r →
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal Cl := by
  sorry

end FiniteEnergyPlane
