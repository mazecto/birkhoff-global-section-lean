import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff

/-- If `g ∈ L^q` of the cylinder (`1 ≤ q ≤ ∞`) and, for every smooth compactly supported
`ρ : ℝ → ℝ`, the convolution `G(s, t) = ∫ ρ(σ) g(s - σ, t) dσ` of `g` with `ρ` in the
`s`-variable vanishes almost everywhere on the cylinder, then `g = 0`. -/
theorem eq_zero_of_sConv_eq_zero (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (g : LpCyl n q)
    (h : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      (fun x : ℝ × ℝ => ∫ σ, ρ σ • g (x.1 - σ, x.2)) =ᵐ[cylMeasure] 0) :
    g = 0 := by
  sorry

end CauchyRiemannIndex
