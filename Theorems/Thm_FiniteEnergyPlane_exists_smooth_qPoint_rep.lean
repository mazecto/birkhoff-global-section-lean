import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For a standard tube structure and admissible weights, there is a `C^∞` map
`F : QDom → L⁴ × L⁴` whose two components, at every point `x` of some ball around `0`, are the
`L⁴` classes of the two components of the pointwise expression `qPoint Jbar χT χN β x`. -/
theorem exists_smooth_qPoint_rep (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b Jbar Jinf Sinf)
    (δ δT : ℝ) (hδ : δ < 0) (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ)
    (hβ : IsLeftCutoff β) :
    ∃ ε > 0, ∃ F : QDom → LpCyl 1 4 × LpCyl 1 4, ContDiff ℝ ∞ F ∧ ∀ x ∈ ball (0 : QDom) ε,
      ((F x).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] (fun q => cToVec (qPoint Jbar χT χN β x q).1) ∧
      ((F x).2 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] (fun q => cToVec (qPoint Jbar χT χN β x q).2) := by
  sorry

end FiniteEnergyPlane
