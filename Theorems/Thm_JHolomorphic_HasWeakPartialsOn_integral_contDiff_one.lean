import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory

/-- If `uₛ`, `uₜ` are weak partial derivatives of `u` on an open set `U ⊆ ℂ` and `u`, `uₛ`, `uₜ`
are integrable on every compact subset of `U`, then the defining identities
`∫ (∂ₛφ) u = -∫ φ uₛ` and `∫ (∂ₜφ) u = -∫ φ uₜ` also hold for every real `C¹` function `φ` with
compact support in `U`. -/
theorem HasWeakPartialsOn.integral_contDiff_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {u us ut : ℂ → E}
    (h : HasWeakPartialsOn U u us ut)
    (hint : ∀ K ⊆ U, IsCompact K →
      IntegrableOn u K ∧ IntegrableOn us K ∧ IntegrableOn ut K)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    (∫ z, fderiv ℝ φ z 1 • u z = -∫ z, φ z • us z) ∧
      (∫ z, fderiv ℝ φ z Complex.I • u z = -∫ z, φ z • ut z) := by
  sorry

end JHolomorphic
