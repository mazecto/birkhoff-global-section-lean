import Theorems.Thm_BirkhoffGlobalSection_contact_winding_interval_bundle

section


open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff Topology

set_option maxHeartbeats 800000
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff Topology
set_option linter.unusedVariables false


set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem solution :
∀ (v : ℝ × ℝ → Plane)
    (ρ θ : ℝ × ℝ → ℝ) (hθ : Continuous θ) (hρ : ∀ x, 0 < ρ x)
    (hθ0 : ∀ s, θ (0, s) = s)
    (hpolar : ∀ x, v x = ![ρ x * Real.cos (θ x), ρ x * Real.sin (θ x)])
    (P : ℝ) (hperiod : ∀ t s, v (t, s + P) = v (t, s)),
    ∀ t s, θ (t, s + P) = θ (t, s) + P := by
  exact BirkhoffGlobalSection.contact_winding_interval_bundle.2.2.2.1

end

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff Topology

set_option maxHeartbeats 800000
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff Topology
set_option linter.unusedVariables false


set_option autoImplicit false
set_option maxHeartbeats 800000

theorem BirkhoffGlobalSection.normalized_plane_family_angle_shift :
∀ (v : ℝ × ℝ → Plane)
    (ρ θ : ℝ × ℝ → ℝ) (hθ : Continuous θ) (hρ : ∀ x, 0 < ρ x)
    (hθ0 : ∀ s, θ (0, s) = s)
    (hpolar : ∀ x, v x = ![ρ x * Real.cos (θ x), ρ x * Real.sin (θ x)])
    (P : ℝ) (hperiod : ∀ t s, v (t, s + P) = v (t, s)),
    ∀ t s, θ (t, s + P) = θ (t, s) + P := by
  first
  | exact _root_.solution
  | (apply _root_.solution <;> assumption)
