import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped Real

/-- Integration in polar coordinates over an open annular sector `{r e^{iθ} : a < r < b, α < θ < β}` with
`0 ≤ a` and opening `β - α ≤ 2π`: the integral of `f` over the sector equals the integral of
`r • f (r e^{iθ})` over the parameter rectangle. -/
theorem integral_image_circleMap_sector_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {a b α β : ℝ} (ha : 0 ≤ a) (hβ : β ≤ α + 2 * π) :
    ∫ z in (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo a b ×ˢ Ioo α β), f z =
      ∫ p in Ioo a b ×ˢ Ioo α β, p.1 • f (circleMap 0 p.1 p.2) := by
  sorry

end FiniteEnergyPlane
