import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- The graph Cauchy–Riemann map of a chart `Φ : ℂ × ℂ → V 1` for a field `Jt` vanishes on the
zero jet when, on the punctured open unit disk `ball 0 1 \ Γ₀`, the zero section `z ↦ Φ (z, 0)` is
a `Jt`-holomorphic map `u₀`, `Φ` is differentiable with bijective derivative along it, and
`Jt (u₀ z)` squares to `-1`. -/
theorem graphDbarMap_zero_of_isJHolomorphicOn (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΦ : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      DifferentiableAt ℝ Φ (z, 0) ∧ Function.Bijective (fderiv ℝ Φ (z, 0)))
    (hΦ0 : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), Φ (z, 0) = u₀ z)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      (Jt (u₀ z)).comp (Jt (u₀ z)) = -ContinuousLinearMap.id ℝ (V 1))
    (hu : JHolomorphic.IsJHolomorphicOn Jt (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) u₀) :
    graphDbarMap Φ Jt Γ₀ 0 = 0 := by
  sorry

end FiniteEnergyPlane
