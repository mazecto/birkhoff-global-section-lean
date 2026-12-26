import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The end of a plane curve as a `C¹` graph. Let `x, y` be `C¹` functions on the line with `y > 0` and `y' < 0` for `t ≥ T`, `y → 0`,
`x / y → 0` and `x' / y' → 0` as `t → ∞`. There are `b > 0` and a `C¹` function `S` on the line that vanishes with its derivative on
`(-∞, 0]` such that every `η ∈ (0, b)` is `y t` for some `t > T`, and for `t > T` with `y t < b` one has `S (y t) = x t` and
`S' (y t) = x' t / y' t`. -/
theorem exists_contDiff_one_graph (x y x' y' : ℝ → ℝ) (T : ℝ) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hyc : Continuous y') (hxc : Continuous x')
    (hneg : ∀ t ≥ T, y' t < 0) (hpos : ∀ t ≥ T, 0 < y t) (hy0 : Tendsto y atTop (𝓝 0))
    (h1 : ∀ ε > 0, ∀ᶠ t in atTop, |x t| ≤ ε * y t)
    (h2 : ∀ ε > 0, ∀ᶠ t in atTop, |x' t / y' t| ≤ ε) :
    ∃ (S : ℝ → ℝ) (b : ℝ), 0 < b ∧ ContDiff ℝ 1 S ∧ (∀ η ≤ 0, S η = 0 ∧ deriv S η = 0) ∧
      (∀ η ∈ Ioo 0 b, ∃ t > T, y t = η) ∧
      ∀ t > T, y t < b → S (y t) = x t ∧ deriv S (y t) = x' t / y' t := by
  sorry

end FiniteEnergyPlane
