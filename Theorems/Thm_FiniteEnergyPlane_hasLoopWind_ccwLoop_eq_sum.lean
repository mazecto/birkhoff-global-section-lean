import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric

/-- Argument principle for continuous functions. Let `P ⊂ B(c, R)` be finite and `g` continuous and
nowhere zero on `closedBall c R \ P`. Suppose that for each `p ∈ P`, `g` has winding number `m p`
along every counterclockwise circle `t ↦ p + ρ e^{2πit}` of small radius `ρ`. Then `g` has winding
number `∑_{p ∈ P} m p` along the boundary circle `t ↦ c + R e^{2πit}`. -/
theorem hasLoopWind_ccwLoop_eq_sum (g : ℂ → ℂ) (P : Finset ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hP : ∀ p ∈ P, p ∈ ball c R) (hg : ContinuousOn g (closedBall c R \ ↑P))
    (hg0 : ∀ z ∈ closedBall c R \ ↑P, g z ≠ 0) (m : ℂ → ℤ)
    (hm : ∀ p ∈ P, ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r,
      HasLoopWind (fun t => g (p + ccwLoop ρ t)) (m p)) :
    HasLoopWind (fun t => g (c + ccwLoop R t)) (∑ p ∈ P, m p) := by
  sorry

end FiniteEnergyPlane
