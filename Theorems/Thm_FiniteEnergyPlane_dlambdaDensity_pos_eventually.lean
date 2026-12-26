import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz, Definition 2.9 (3): for a finite-energy `J̃`-holomorphic curve on `D \ {0}` with a
nondegenerate puncture at `0`, if `π du` does not vanish identically near `0`, then `π du` has no
zeros near `0`, i.e. `ω₀(∂ₛw, ∂ₜw) > 0` on a punctured neighborhood of `0`. -/
theorem dlambdaDensity_pos_eventually {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u cylEnd P ε)
    (hπ : ∀ r > 0, ∃ z ∈ ball (0 : ℂ) r \ {0}, dlambdaDensity H u z ≠ 0) :
    ∃ r > 0, ∀ z ∈ ball (0 : ℂ) r \ {0}, 0 < dlambdaDensity H u z := by
  sorry

end FiniteEnergyPlane
