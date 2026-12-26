import Mathlib.Analysis.Convex.Gauge
import Theorems.Thm_BirkhoffGlobalSection_gauge_inverse_contact_pullback

open scoped ContDiff Topology
open BirkhoffGlobalSection Set

theorem BirkhoffGlobalSection.gauge_inverse_contact_weight (B : Set Phase) (h0 : B ∈ 𝓝 (0 : Phase))
    (hb : Bornology.IsVonNBounded ℝ B) (u : Phase) (hu : u ∈ unitThreeSphere)
    (hG : ContDiffAt ℝ ∞ (fun x : Phase => (gauge B x)⁻¹ • x) u) :
    let G : Phase → Phase := fun x => (gauge B x)⁻¹ • x
    let f : Phase → ℝ := fun x => zNormSq (G x) + wNormSq (G x)
    0 < f u ∧ ContDiffAt ℝ ∞ f u ∧
      (∀ v : Phase, phaseRadialContact (G u) (fderiv ℝ G u v) =
        f u * phaseRadialContact u v) := by sorry
