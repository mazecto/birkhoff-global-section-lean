import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Change of parameters for the characteristic field: for a reparametrization `φ` of the
parameter plane, `Dφ(ζ) V_{e∘φ}(ζ) = det Dφ(ζ) · V_e(φ ζ)`. -/
theorem det_smul_charField_comp (e : ℂ → V 1) (φ : ℂ → ℂ) (ζ : ℂ)
    (he : DifferentiableAt ℝ e (φ ζ)) (hφ : DifferentiableAt ℝ φ ζ) :
    LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) • charField e (φ ζ) =
      fderiv ℝ φ ζ (charField (fun ζ => e (φ ζ)) ζ) := by
  sorry

end FiniteEnergyPlane
