import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `w` be a finite-energy `J̃`-holomorphic curve on `{|z| > 1}`, and let `P = (x, T)` be a
periodic Reeb orbit of Conley–Zehnder index at least `3`, possibly degenerate. Suppose that the loops
of `proj ∘ w` on large circles are uniformly close to phase shifts `x(T · + d)`, where `d` may depend
on the circle, and that on every large circle without zeros of `π ∂ₛw` the winding number of `π ∂ₛw`
in the global frame of `ξ` is `0`. Then `w` converges exponentially to `P` at `∞` in the sense of
`IsNondegenerateEnd`. -/
theorem isNondegenerateEnd_cylInf_of_loops_close_of_hasLoopWind (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J {z | 1 < ‖z‖} w)
    (hloop : ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS H w (ccwLoop ρ) t - P.x (P.T * t + d)‖ ≤ ε)
    (hwind : ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, (∀ t : ℝ, piDs H w (ccwLoop ρ t) ≠ 0) →
      HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0) :
    IsNondegenerateEnd H w cylInf P 1 := by
  sorry

end FiniteEnergyPlane
