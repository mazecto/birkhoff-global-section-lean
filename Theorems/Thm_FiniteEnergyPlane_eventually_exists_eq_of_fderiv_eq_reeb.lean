import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A Reeb trajectory through a point of an immersed family positive against the Reeb field passes to later parameters in positive time and to earlier parameters in negative time. -/
theorem eventually_exists_eq_of_fderiv_eq_reeb (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (F : ℝ × ℂ → V 1) (p : ℝ × ℂ) (hF : ContDiffAt ℝ 1 F p)
    (hFS : ∀ᶠ q in 𝓝 p, F q ∈ energySurface H) (hinj : Function.Injective (fderiv ℝ F p))
    (c : ℝ) (hc : 0 < c) (v : ℂ) (hcv : fderiv ℝ F p (c, v) = reeb H (F p))
    (y : ℝ → V 1) (hy : IsReebTrajectory H y) (b : ℝ) (hb : y b = F p)
    (N : Set (ℝ × ℂ)) (hN : N ∈ 𝓝 p) :
    (∀ᶠ s in 𝓝[>] b, ∃ q ∈ N, p.1 < q.1 ∧ F q = y s) ∧
      ∀ᶠ s in 𝓝[<] b, ∃ q ∈ N, q.1 < p.1 ∧ F q = y s := by
  sorry

end FiniteEnergyPlane
