import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Finite Hofer energy controls the Dirichlet energy on compact regions. Let `u` be `J̃`-holomorphic on
an open set `U ⊆ ℂ` with finite Hofer energy there, and let `u(U)` lie in a compact set `Q` that avoids
the origin. Then `∫_U |Du|² < ∞`. -/
theorem lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (Q : Set (V n)) (hQ : IsCompact Q) (hQ₀ : (0 : V n) ∉ Q)
    (u : ℂ → V n) (hmaps : Set.MapsTo u U Q)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) (hE : energy H U u < ⊤) :
    ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ := by
  sorry

end FiniteEnergyPlane
