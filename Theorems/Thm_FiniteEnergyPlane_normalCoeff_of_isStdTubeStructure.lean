import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For a standard tube structure, the normal coefficient `normalCoeff Jbar` is smooth,
`1`-periodic in `t`, exponentially asymptotic to `Sinf` at rate `b`, and the pull-back of a smooth
zero-order term on the plane (`IsPlaneCoeff`); `Sinf` is smooth. -/
theorem normalCoeff_of_isStdTubeStructure (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b Jbar Jinf Sinf) :
    (∀ i j, ContDiff ℝ ∞ (fun x : ℝ × ℝ => normalCoeff Jbar x i j)) ∧
      (∀ s t : ℝ, normalCoeff Jbar (s, t + 1) = normalCoeff Jbar (s, t)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) ∧
      IsExpAsymptoticTo (normalCoeff Jbar) Sinf b ∧
      IsPlaneCoeff (normalCoeff Jbar) := by
  sorry

end FiniteEnergyPlane
