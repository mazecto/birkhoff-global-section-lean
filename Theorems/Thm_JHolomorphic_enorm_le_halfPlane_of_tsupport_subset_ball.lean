import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Sup bound on the closed upper half-plane, `p > 2`. Write `H = {Im z > 0}`. There is a
constant `C` such that for every real `c`, every `ρ > 0` and every `ξ : ℂ → E` that is continuous
on the closed half-plane `{Im z ≥ 0}`, of class `C¹` on `H`, with `tsupport ξ` contained in the
disc `B(c, ρ)` centred on the real axis, and with partial derivatives `ξₛ = Dξ(·) 1`,
`ξₜ = Dξ(·) i` in `L^p(H)`, one has `‖ξ(z)‖ ≤ C ρ^{1-2/p} (‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)})` for
every `z` with `Im z ≥ 0`. -/
theorem enorm_le_halfPlane_of_tsupport_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (c ρ : ℝ), 0 < ρ → ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (c : ℂ) ρ →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal (C * ρ ^ (1 - 2 / p)) *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})) := by
  sorry

end JHolomorphic
