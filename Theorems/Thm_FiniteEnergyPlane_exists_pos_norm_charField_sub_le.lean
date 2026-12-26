import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- The characteristic field depends continuously on the map. On a compact set, maps that are `C²`-close to `e` have characteristic fields that are `C¹`-close to that of `e`. -/
theorem exists_pos_norm_charField_sub_le (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (K : Set ℂ) (hK : IsCompact K) (η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∀ e' : ℂ → V 1, ContDiff ℝ ∞ e' → (∀ m ≤ 2, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) →
      ∀ z ∈ K, ‖charField e' z - charField e z‖ ≤ η ∧ ‖fderiv ℝ (charField e') z - fderiv ℝ (charField e) z‖ ≤ η := by
  sorry

end FiniteEnergyPlane
