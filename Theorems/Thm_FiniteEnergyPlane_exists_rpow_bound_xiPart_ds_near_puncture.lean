import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: decay of the contact-plane part of the
derivative at a nondegenerate puncture. Let `u` be a finite-energy `J̃`-holomorphic curve on the
punctured disk `B(z, r) \ {z}` with a nondegenerate end at `z` (sign `ε = ±1`) along the
cylindrical coordinates `cylEndAt z`. Let `π(ζ) = (J̃_{id} - J̃_0)(u ζ) (∂ₛu(ζ))` be the
contact-plane part of `∂ₛu` (`id` and `0` the constant fields). Then for some `δ > 0`, real
`β > 0` and `K`, at every `ζ` with `0 < |ζ - z| < δ`:
`‖π(ζ)‖ ≤ K ‖u ζ‖ |ζ - z|^(β - 1)` and `‖Dπ(ζ)‖ ≤ K ‖u ζ‖ |ζ - z|^(β - 2)`. -/
theorem exists_rpow_bound_xiPart_ds_near_puncture {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : IsFiniteEnergyCurve H J (ball z r \ {z}) u) (Q : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ δ > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ ζ : ℂ, 0 < ‖ζ - z‖ → ‖ζ - z‖ < δ →
      ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (u ζ) - Jtilde H (fun _ => 0) (u ζ))
          (fderiv ℝ u ζ 1)‖ ≤ K * ‖u ζ‖ * ‖ζ - z‖ ^ (β - 1) ∧
      ‖fderiv ℝ (fun ζ' : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (u ζ') -
          Jtilde H (fun _ => 0) (u ζ')) (fderiv ℝ u ζ' 1)) ζ‖ ≤
        K * ‖u ζ‖ * ‖ζ - z‖ ^ (β - 2) := by
  sorry

end FiniteEnergyPlane
