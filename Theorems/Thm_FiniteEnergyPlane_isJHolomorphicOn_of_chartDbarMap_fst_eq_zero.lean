import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- zeros of the chart Cauchy–Riemann map with a `C¹` representative are holomorphic. Let `Φ` be
smooth on `D × B_r` and `J` continuous on an open set `O`. Let `x = (x₀, x₁, x₂)` be an `L⁴` 2-jet and
`v` a map `C¹` on `D` with `x₀ = v` and `x₁ = Dv` a.e. on the open disk, `v(D) ⊆ B_r` and
`Φ(z, v z) ∈ O` on `D`. If the first component of `chartDbarMap Φ J x` vanishes, then
`z ↦ Φ(z, v z)` is `J`-holomorphic on the open unit disk. -/
theorem isJHolomorphicOn_of_chartDbarMap_fst_eq_zero (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContinuousOn J O)
    (x : DiskJet2) (v : ℂ → V 1) (hv : ContDiffOn ℝ 1 v (closedBall 0 1))
    (hv0 : (x.1 : ℂ → V 1) =ᵐ[diskMeasure] v)
    (hv1 : (x.2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v)
    (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, v z ∈ ball (0 : V 1) r)
    (hvO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, v z) ∈ O)
    (h0 : (chartDbarMap Φ J x).1 = 0) :
    JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, v z)) := by
  sorry

end FiniteEnergyPlane
