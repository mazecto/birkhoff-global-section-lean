import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `p > 2`. A sequence of `C¹` functions `u_n` on the closed unit disk `D` with `‖u_n‖_{L^p}` and
`‖Du_n‖_{L^p}` bounded by one constant (norms on the open disk) has a subsequence converging uniformly
on `D`. -/
theorem exists_subseq_tendstoUniformlyOn_closedBall (p : ℝ) (hp : 2 < p) (u : ℕ → ℂ → ℂ)
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) (closedBall 0 1)) (B : ℝ≥0)
    (hB : ∀ n, eLpNorm (u n) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ B)
    (hD : ∀ n, eLpNorm (fun z => fderiv ℝ (u n) z) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℂ → ℂ,
      TendstoUniformlyOn (fun i => u (ψ i)) v atTop (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
