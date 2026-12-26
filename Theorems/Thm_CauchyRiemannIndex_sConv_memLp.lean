import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory
open scoped ENNReal

/-- For `g ∈ L^q(ℝ × S¹, ℝ²ⁿ)` (`1 ≤ q ≤ ∞`) and a continuous integrable `ρ : ℝ → ℝ`, the
convolution of `g` with `ρ` in the `s`-variable, `G(s, t) = ∫ ρ(σ) g(s - σ, t) dσ`, lies in
`L^q(ℝ × S¹, ℝ²ⁿ)`. -/
theorem sConv_memLp (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (g : LpCyl n q) (ρ : ℝ → ℝ)
    (hρ : Continuous ρ) (hρi : Integrable ρ) :
    MemLp (fun x : ℝ × ℝ => ∫ σ, ρ σ • g (x.1 - σ, x.2)) q cylMeasure := by
  sorry

end CauchyRiemannIndex
