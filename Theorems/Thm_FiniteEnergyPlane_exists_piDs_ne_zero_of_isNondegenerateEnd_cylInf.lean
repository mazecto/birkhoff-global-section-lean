import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Near a nondegenerate puncture at `∞` (Hryniewicz, Definition 2.9, either sign) of a
finite-energy curve on `{|z| > R}`, if `π ∂ₛu` has nonzero values at arbitrarily large `|z|`, then
it has no zeros at all on some region `{|z| > R'}`. -/
theorem exists_piDs_ne_zero_of_isNondegenerateEnd_cylInf (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (R : ℝ) (u : ℂ → V 1) (hu : IsFiniteEnergyCurve H J {z | R < ‖z‖} u) (P : ReebOrbit H)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u cylInf P ε)
    (hfreq : ∀ R' : ℝ, ∃ z : ℂ, R' < ‖z‖ ∧ piDs H u z ≠ 0) :
    ∃ R' : ℝ, ∀ z : ℂ, R' < ‖z‖ → piDs H u z ≠ 0 := by
  sorry

end FiniteEnergyPlane
