import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The condition `μ_CZ ≥ 3` is open (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc(ℝ⁴)`, with strictly star-shaped levels,
let `P` be a periodic Reeb orbit of `H` of Conley–Zehnder index at least `3`, possibly degenerate, and let `Ps k` be periodic orbits
of `Hs k` with the same image and period. Then `Ps k` has index at least `3` for all large `k`. -/
theorem eventually_isCZAtLeast_three_of_level_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T) :
    ∀ᶠ k in atTop, (Ps k).IsCZAtLeast 3 := by
  sorry

end FiniteEnergyPlane
