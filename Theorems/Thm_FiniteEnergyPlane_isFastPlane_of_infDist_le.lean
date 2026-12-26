import Definitions.Def_FiniteEnergyPlane_CylClose

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A `J̃`-holomorphic plane close to a fast plane that approaches the orbit at a window rate is
fast. Let `u` be a fast finite-energy plane asymptotic to `P` at `∞`, and let `δ < 0` be such that
every eigenvalue of `A_P` below `δ` has winding number at most `1` and every eigenvalue above `δ`
has winding number at least `2`. Let `f : ℂ → V 1` be smooth, avoid `0`, be `J̃`-holomorphic and
asymptotic to `P` at `∞`, be `ε`-close to `u` in the sense of `IsCylCloseTo` for some `ε`, and have
distance from `proj (f z)` to the image of `P` at most `C (1 + ‖z‖)^{δ/2π}`. Then `f` is a fast
finite-energy plane. -/
theorem isFastPlane_of_infDist_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (δ : ℝ) (hδ : δ < 0)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → (μ < δ ∧ k ≤ 1) ∨ (δ < μ ∧ 2 ≤ k))
    (ε : ℝ) (f : ℂ → V 1) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ z, f z ≠ 0)
    (hfJ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ f)
    (hfP : IsNondegenerateEnd H f cylInf P 1) (hclose : IsCylCloseTo H ε f u)
    (C : ℝ) (hrate : ∀ z, infDist (proj H (f z)) (Set.range P.x) ≤
      C * (1 + ‖z‖) ^ (δ / (2 * π))) :
    IsFastPlane H J f := by
  sorry

end FiniteEnergyPlane
