import Definitions.Def_FiniteEnergyPlane_Tube

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Exponential `C^∞` decay on a tube is preserved under composition with a map that is smooth
near the limit. Let `g(t, w)` be smooth and `1`-periodic in `t` on `ℝ × ball 0 (2ρ)`, with values
in an open set `U` for `|w| ≤ ρ`, let `G` be smooth on `U`, and let `f(s, t, w) - g(t, w)` decay
like `e^{-bs}` in `C^∞`, uniformly in `t` and `w ∈ ball 0 ρ`. Then `G(f(s, t, w)) - G(g(t, w))`
decays like `e^{-bs}` in `C^∞`, uniformly in `t` and `w ∈ ball 0 ρ`. -/
theorem expDecayCInftyTube_comp_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : E → F) (U : Set E) (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (g : ℝ × ℂ → E) (hg : ContDiffOn ℝ ∞ g (Set.univ ×ˢ ball (0 : ℂ) (2 * ρ)))
    (hgper : ∀ (t : ℝ) (w : ℂ), g (t + 1, w) = g (t, w))
    (hgU : ∀ (t : ℝ) (w : ℂ), w ∈ closedBall (0 : ℂ) ρ → g (t, w) ∈ U)
    (f : ℝ × ℝ × ℂ → E)
    (hf : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => f q - g (q.2.1, q.2.2)) ρ b) :
    ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => G (f q) - G (g (q.2.1, q.2.2))) ρ b := by
  sorry

end FiniteEnergyPlane
