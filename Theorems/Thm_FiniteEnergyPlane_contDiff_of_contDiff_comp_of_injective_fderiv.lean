import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A continuous path `c` in the parameter plane of a smooth immersion `e` is smooth as soon as
its image path `e ∘ c` is smooth (it suffices that `De` is injective at the points `c t`). -/
theorem contDiff_of_contDiff_comp_of_injective_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : ℂ → F) (he : ContDiff ℝ ∞ e) (c : ℝ → ℂ)
    (hc : Continuous c) (hinj : ∀ t, Function.Injective (fderiv ℝ e (c t)))
    (hec : ContDiff ℝ ∞ (fun t => e (c t))) : ContDiff ℝ ∞ c := by
  sorry

end FiniteEnergyPlane
