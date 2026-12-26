import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `v` be a fast finite-energy plane, and let `f n` be finite-energy `J̃`-holomorphic curves on
the balls `B(0, r n)`, `r n → ∞`, each injective on its ball, converging to `v` in `C^∞_loc(ℂ)`.
Then `v` is embedded. -/
theorem isEmbeddedPlane_of_tendstoCInftyLocOn_of_injOn (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (v : ℂ → V 1) (hv : IsFastPlane H J v)
    (f : ℕ → ℂ → V 1) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (hf : ∀ n, IsFiniteEnergyCurve H J (ball 0 (r n)) (f n))
    (hinj : ∀ n, Set.InjOn (f n) (ball 0 (r n)))
    (hconv : JHolomorphic.TendstoCInftyLocOn f v Set.univ) :
    IsEmbeddedPlane v := by
  sorry

end FiniteEnergyPlane
