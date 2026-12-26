import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_DbarRegularity_cauchyRiemann_lp_complex
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

namespace JHolomorphic

open MeasureTheory

/-- For `1 < p < ∞` and a complex structure `J₀` on the finite-dimensional real space `E` there is
`C` such that every `C¹` map `g : ℂ → E` with compact support satisfies
`‖g_s‖_p + ‖g_t‖_p ≤ C ‖g_s + J₀ g_t‖_p`. -/
theorem eLpNorm_fderiv_le_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) :
    ∃ C : ℝ, ∀ g : ℂ → E, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm (fun z => fderiv ℝ g z 1) (ENNReal.ofReal p) volume +
          eLpNorm (fun z => fderiv ℝ g z Complex.I) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun z => fderiv ℝ g z 1 + J₀ (fderiv ℝ g z Complex.I)) (ENNReal.ofReal p)
            volume := by
  sorry

end JHolomorphic
