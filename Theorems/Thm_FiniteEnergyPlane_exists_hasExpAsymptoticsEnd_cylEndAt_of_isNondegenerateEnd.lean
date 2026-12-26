import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Exponential `C^∞` asymptotics at an interior puncture. Let `u` be a finite-energy
`J̃`-holomorphic curve on the punctured disc `B(z, r) \ {z}` whose end at `z` (in the cylindrical
coordinates `cylEndAt z`) is nondegenerate over a periodic Reeb orbit `Q` with sign `ε = ±1`
(`IsNondegenerateEnd`; `Q` itself is not assumed nondegenerate). Then for some rate `b > 0` the end
converges to the trivial cylinder over `Q` exponentially fast in `C^∞`
(`HasExpAsymptoticsEnd H u (cylEndAt z) Q ε b`). -/
theorem exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : IsFiniteEnergyCurve H J (ball z r \ {z}) u) (Q : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ b > 0, HasExpAsymptoticsEnd H u (cylEndAt z) Q ε b := by
  sorry

end FiniteEnergyPlane
