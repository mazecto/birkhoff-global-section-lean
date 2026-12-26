import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace FiniteEnergyPlane

open scoped Real ContDiff

/-- Let `ψ : ℝ → ℂ` be smooth, `1`-periodic and nowhere zero, with `ψ(t) = |ψ(t)| e^{iα(t)}` for a
continuous `α` with `α(1) = α(0)`. Then `ψ = exp ∘ L` for a smooth `1`-periodic `L : ℝ → ℂ`. -/
theorem exists_contDiff_periodic_log (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hper : Function.Periodic ψ 1) (hne : ∀ t, ψ t ≠ 0) (α : ℝ → ℝ) (hα : Continuous α)
    (hpol : ∀ t, ψ t = (‖ψ t‖ : ℂ) * Complex.exp ((α t : ℂ) * Complex.I)) (h01 : α 1 = α 0) :
    ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧ Function.Periodic L 1 ∧ ∀ t, Complex.exp (L t) = ψ t := by
  sorry

end FiniteEnergyPlane
