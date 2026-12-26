import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Stability of the half-plane `L^p` estimate for `∂ₛ + A ∂ₜ` under perturbation of `A`. Let
`A` be a complex structure on a finite-dimensional real vector space `E` and `L ⊆ E` a subspace with
`E = L ⊕ A L`. Then there are `δ > 0` and `C` such that for every linear `B` with `‖B - A‖ < δ` and
every compactly supported `ξ`, continuous on the closed upper half-plane, `C¹` in the open upper
half-plane `H`, with `ξ(x) ∈ L` on the real axis and with partial derivatives in `L^p(H)`, `1 < p`,
`‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)} ≤ C ‖ξₛ + B ξₜ‖_{L^p(H)}`. -/
theorem exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p)
    (L : Submodule ℝ E) (A : E →L[ℝ] E) (hA : A.comp A = -ContinuousLinearMap.id ℝ E)
    (hL : IsCompl L (L.map (A : E →ₗ[ℝ] E))) :
    ∃ δ > 0, ∃ C : ℝ, ∀ B : E →L[ℝ] E, ‖B - A‖ < δ →
      ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + B (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
  sorry

end FiniteEnergyPlane
