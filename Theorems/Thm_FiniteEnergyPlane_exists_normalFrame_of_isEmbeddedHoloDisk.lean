import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A complex normal frame along an embedded holomorphic disk with boundary on a disk in `S` near its
elliptic point, adapted to the boundary condition. In the setting of Hofer (1993), § 3, Theorem 17
(`e`, `z₀`, `u₀`, `c₀` as in `exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk`), there is a field
`N z : ℂ →L[ℝ] V 1` smooth on the closed unit disk such that
* `N z` is complex linear for `J̃₀(u₀ z)`;
* `N z` is complementary to the tangent plane of `u₀`: `Du₀(z) a + N z b = 0` only for `a = b = 0`;
* on the boundary, `N(e^{2πit}) 1` is tangent to the surface `e` at `c₀ t`. -/
theorem exists_normalFrame_of_isEmbeddedHoloDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ N : ℂ → ℂ →L[ℝ] V 1, ContDiffOn ℝ ∞ N (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
        N z (Complex.I * ν) = Jtilde H J₀ (u₀ z) (N z ν)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ a b : ℂ,
        fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0) ∧
      ∀ t : ℝ, N (ccwLoop 1 t) 1 ∈ Set.range (fderiv ℝ e (c₀ t)) := by
  sorry

end FiniteEnergyPlane
