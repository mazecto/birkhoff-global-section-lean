import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

/-- A locally integrable `f : ℝ → E` that weakly solves `f' + Λ' f = 0`, i.e.
`∫ (-η' + Λ' η) • f = 0` for every smooth compactly supported `η`, equals `e^{-Λ} • C` almost
everywhere for some constant `C`. -/
theorem ode_weak_ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Λ : ℝ → ℝ) (hΛ : ContDiff ℝ ∞ Λ) (f : ℝ → E)
    (hf : LocallyIntegrable f volume)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ s, (-deriv η s + deriv Λ s * η s) • f s = 0) :
    ∃ C : E, ∀ᵐ s, f s = Real.exp (-Λ s) • C := by
  sorry

end FiniteEnergyPlane
