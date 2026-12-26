import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace FiniteEnergyPlane

open MeasureTheory
open scoped NNReal ENNReal

/-- For `1 < p < ∞` there is `C` such that every Lipschitz `f : ℂ → ℂ` with compact support
satisfies `‖Df‖_{L^p(ℂ)} ≤ C ‖∂ₛf + i ∂ₜf‖_{L^p(ℂ)}`, with the pointwise derivative `Df`
(`0` where `f` is not differentiable). -/
theorem eLpNorm_fderiv_le_of_lipschitzWith (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (f : ℂ → ℂ), LipschitzWith K f → HasCompactSupport f →
      eLpNorm (fun z => fderiv ℝ f z) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (fun z => fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)
          (ENNReal.ofReal p) volume := by
  sorry

end FiniteEnergyPlane
