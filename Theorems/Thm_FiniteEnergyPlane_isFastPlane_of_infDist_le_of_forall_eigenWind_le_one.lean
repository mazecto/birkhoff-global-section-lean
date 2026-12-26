import Definitions.Def_FiniteEnergyPlane_CylClose

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u` be a fast finite-energy plane for a compatible structure `J₀`, asymptotic to `P` at `∞`. Let `J` be another
compatible structure and `δ < 0` such that every eigenvalue `≤ δ` of the asymptotic operator of `P` for `J` has winding
number at most `1`. If `f : ℂ → V 1` is smooth, avoids `0`, is `J̃`-holomorphic for `J`, is asymptotic to `P` at `∞`,
is `ε`-close to `u` in the sense of `IsCylCloseTo` for some `ε`, and `proj (f z)` has distance at most
`C (1 + ‖z‖)^{δ/2π}` from the image of `P`, then `f` is a fast finite-energy plane for `J`. -/
theorem isFastPlane_of_infDist_le_of_forall_eigenWind_le_one (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J₀ u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (δ : ℝ) (hδ : δ < 0)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → μ ≤ δ → k ≤ 1)
    (ε : ℝ) (f : ℂ → V 1) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ z, f z ≠ 0)
    (hfJ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ f)
    (hfP : IsNondegenerateEnd H f cylInf P 1) (hclose : IsCylCloseTo H ε f u)
    (C : ℝ) (hrate : ∀ z, infDist (proj H (f z)) (Set.range P.x) ≤
      C * (1 + ‖z‖) ^ (δ / (2 * π))) :
    IsFastPlane H J f := by
  sorry

end FiniteEnergyPlane
