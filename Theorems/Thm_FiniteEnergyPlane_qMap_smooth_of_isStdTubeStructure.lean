import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For a standard tube structure, `qMap` is `C^∞` on a ball around `0`, vanishes at `0`, and
its derivative at `0` is upper triangular: on tangential directions `(ζ, 0, 0)` its first component
is `∂ₛ + J₀ ∂ₜ + χT'` applied to `ζ` and its second component vanishes; on normal directions
`(0, 0, ζ)` its second component is `∂ₛ + J₀ ∂ₜ + normalCoeff Jbar + χN'` applied to `ζ`. -/
theorem qMap_smooth_of_isStdTubeStructure (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b Jbar Jinf Sinf)
    (δ δT : ℝ) (hδ : δ < 0) (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ)
    (hβ : IsLeftCutoff β) :
    ∃ ε > 0, ContDiffOn ℝ ∞ (qMap Jbar χT χN β) (ball 0 ε) ∧ qMap Jbar χT χN β 0 = 0 ∧
      (∀ ζ : ↥(W1p 4 1),
        (((fderiv ℝ (qMap Jbar χT χN β) 0 (ζ, 0, 0)).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
            crApply (fun x => deriv χT x.1 • (1 : Mat 1)) (ζ : Triple 1 4)) ∧
          (fderiv ℝ (qMap Jbar χT χN β) 0 (ζ, 0, 0)).2 = 0) ∧
      ∀ ζ : ↥(W1p 4 1),
        ((fderiv ℝ (qMap Jbar χT χN β) 0 (0, 0, ζ)).2 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
          crApply (fun x => normalCoeff Jbar x + deriv χN x.1 • (1 : Mat 1)) (ζ : Triple 1 4) := by
  sorry

end FiniteEnergyPlane
