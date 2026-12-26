import Mathlib.Analysis.Convex.Gauge
import Theorems.Thm_BirkhoffGlobalSection_radial_rescaling_contact_pullback
open scoped ContDiff Topology
open BirkhoffGlobalSection Filter Set

theorem BirkhoffGlobalSection.gauge_inverse_contact_pullback (B : Set Phase) (u v : Phase)
    (hu : u ∈ unitThreeSphere)
    (hG : ContDiffAt ℝ ∞ (fun x : Phase => (gauge B x)⁻¹ • x) u) :
    let G : Phase → Phase := fun x => (gauge B x)⁻¹ • x
    phaseRadialContact (G u) (fderiv ℝ G u v) =
      (zNormSq (G u) + wNormSq (G u)) * phaseRadialContact u v := by sorry
