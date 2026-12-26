import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), § 7.2.3. Let `P` be a periodic Reeb orbit of Conley–Zehnder index
at least `3` such that every periodic orbit of period at most `P.T` is nondegenerate, and let `U`
satisfy `IsPlaneOpenBook` with `l ≥ 1`. Every Reeb trajectory `y` with `y 0 ∉ x(ℝ)` meets every leaf
`pageMap H U (θ, ·)` at times larger than any given `n` and at times smaller than any given `n`. -/
theorem exists_hit_of_isPlaneOpenBook (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate)
    (l : ℕ) (hl : 1 ≤ l) (U : ℝ × ℂ → V 1) (hU : IsPlaneOpenBook H J P l U)
    (y : ℝ → V 1) (hy : IsReebTrajectory H y) (hy₀ : y 0 ∉ Set.range P.x) (θ n : ℝ) :
    (∃ t > n, y t ∈ Set.range (fun z => pageMap H U (θ, z))) ∧
      (∃ t < n, y t ∈ Set.range (fun z => pageMap H U (θ, z))) := by
  sorry

end FiniteEnergyPlane
