import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Let `1 < p < ∞`, let `J₀` be a complex structure on the finite-dimensional real space `E`
(`J₀ ∘ J₀ = -1`), and let `L ⊆ E` be a linear subspace with `E = L ⊕ J₀ L`. Write
`H = {Im z > 0}` for the open upper half-plane. There is a constant `C` such that for every
`ξ : ℂ → E` with compact support, continuous on the closed half-plane `{Im z ≥ 0}`, of class `C¹`
on `H`, with `ξ(x) ∈ L` for real `x` and with partial derivatives `ξₛ = Dξ(·) 1`,
`ξₜ = Dξ(·) i` in `L^p(H)`,
`‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)} ≤ C ‖ξₛ + J₀ ξₜ‖_{L^p(H)}`. -/
theorem eLpNorm_partials_le_halfPlane_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
  sorry

end JHolomorphic
