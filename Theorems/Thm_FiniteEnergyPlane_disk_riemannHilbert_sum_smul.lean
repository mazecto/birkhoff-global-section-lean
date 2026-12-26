import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Real-linear combinations of smooth solutions of the homogeneous problem
`∂ₛw + i ∂ₜw + A w = 0` on the unit disk with boundary values `w(e^{2πit}) ∈ ℝ φ(t)`
are again such solutions. -/
theorem disk_riemannHilbert_sum_smul (A : ℂ → ℂ →L[ℝ] ℂ) (φ : ℝ → ℂ) {ι : Type*} [Fintype ι]
    (b : ι → ℂ → ℂ) (a : ι → ℝ)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds (b i) z + Complex.I * dt (b i) z + A z (b i z) = 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, b i (ccwLoop 1 t) = r • φ t) :
    ContDiffOn ℝ ∞ (fun z => ∑ i, a i • b i z) (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds (fun z => ∑ i, a i • b i z) z +
        Complex.I * dt (fun z => ∑ i, a i • b i z) z + A z (∑ i, a i • b i z) = 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, ∑ i, a i • b i (ccwLoop 1 t) = r • φ t := by
  sorry

end FiniteEnergyPlane
