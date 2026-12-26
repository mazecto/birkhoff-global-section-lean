import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Let `2 ≤ p < ∞`, `N ≥ 1` and `h = 1/N`. Every `C¹` map `u : ℝ × ℝ → ℝ²ⁿ` satisfies
`∫_{ℝ × [0,1)} |u|^p ≤ 3^{p-1} (N^{p-1} ∫_ℝ (∫_{[s, s+h] × [0,1)} |u|²)^{p/2} ds
  + N^{-p} (∫_{ℝ × [0,1)} |∂ₛu|^p + ∫_{ℝ × [0,1)} |∂ₜu|^p))`.

The `L^p` norm on the strip `ℝ × [0,1)` is controlled by the `L²` amalgam norm over slabs of
width `h` plus `h^p` times the `L^p` norms of the first derivatives, with constants explicit
in `h`. -/
theorem lintegral_rpow_le_slab_L2_add_derivatives (n : ℕ) (p : ℝ) (hp : 2 ≤ p) (N : ℕ)
    (hN : 1 ≤ N) (u : ℝ × ℝ → Vec n) (hu : ContDiff ℝ 1 u) :
    ∫⁻ x, ‖u x‖ₑ ^ p ∂cylMeasure ≤
      (3 : ℝ≥0∞) ^ (p - 1) *
        ((N : ℝ≥0∞) ^ (p - 1) *
            (∫⁻ s : ℝ, (∫⁻ x in Set.Icc s (s + 1 / (N : ℝ)) ×ˢ Set.Ico (0 : ℝ) 1,
              ‖u x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) +
          (N : ℝ≥0∞) ^ (-p) *
            (∫⁻ x, ‖partialS u x‖ₑ ^ p ∂cylMeasure + ∫⁻ x, ‖partialT u x‖ₑ ^ p ∂cylMeasure)) := by
  sorry

end CauchyRiemannIndex
