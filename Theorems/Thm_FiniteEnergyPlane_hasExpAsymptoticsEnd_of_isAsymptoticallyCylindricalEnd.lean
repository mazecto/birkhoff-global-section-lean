import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A finite-energy `J̃`-holomorphic curve on `D \ {0}` that is asymptotically cylindrical over a
nondegenerate periodic Reeb orbit `P` at the puncture converges to the trivial cylinder over `P`
exponentially fast in `C^∞`, for some rate `b > 0`. In particular the puncture satisfies
Hryniewicz, Definition 2.9 (1), (2), (4). -/
theorem hasExpAsymptoticsEnd_of_isAsymptoticallyCylindricalEnd {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (hP : P.IsNondegenerate)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hac : IsAsymptoticallyCylindricalEnd H u cylEnd P ε) :
    ∃ b > 0, HasExpAsymptoticsEnd H u cylEnd P ε b := by
  sorry

end FiniteEnergyPlane
