import Definitions.Def_BirkhoffGlobalSection_ConvexRegularizationModel

open BirkhoffGlobalSection Filter Set
open scoped ContDiff Topology

theorem ConvexAnalysis.convex_frontier_radial_derivative_positive (K : Set Phase)
    (hcompact : IsCompact K) (hK : Convex ℝ K) (h0 : (0 : Phase) ∈ interior K)
    (F : Phase → ℝ) (hzero : ∀ x ∈ frontier K, F x = 0)
    (y : Phase) (hy : y ∈ frontier K) (hc : ContDiffAt ℝ ∞ F y)
    (hregular : fderiv ℝ F y ≠ 0)
    (hcurv : ∀ v : Phase, v ≠ 0 → fderiv ℝ F y v = 0 →
      0 < fderiv ℝ (fun x => fderiv ℝ F x v) y v) : 0 < fderiv ℝ F y y := by sorry
