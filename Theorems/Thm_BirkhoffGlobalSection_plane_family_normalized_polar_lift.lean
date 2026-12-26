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
    (hv : Continuous v) (hne : ∀ x, v x ≠ 0)
    (hzero : ∀ s, v (0, s) = ![Real.cos s, Real.sin s]),
    ∃ ρ θ : ℝ × ℝ → ℝ, Continuous ρ ∧ Continuous θ ∧
      (∀ x, 0 < ρ x) ∧ (∀ s, θ (0, s) = s) ∧
      ∀ x, v x = ![ρ x * Real.cos (θ x), ρ x * Real.sin (θ x)] := by
  exact BirkhoffGlobalSection.contact_winding_interval_bundle.2.1

end

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff Topology

set_option maxHeartbeats 800000
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff Topology
set_option linter.unusedVariables false


set_option autoImplicit false
set_option maxHeartbeats 800000

theorem BirkhoffGlobalSection.plane_family_normalized_polar_lift :
∀ (v : ℝ × ℝ → Plane)
    (hv : Continuous v) (hne : ∀ x, v x ≠ 0)
    (hzero : ∀ s, v (0, s) = ![Real.cos s, Real.sin s]),
    ∃ ρ θ : ℝ × ℝ → ℝ, Continuous ρ ∧ Continuous θ ∧
      (∀ x, 0 < ρ x) ∧ (∀ s, θ (0, s) = s) ∧
      ∀ x, v x = ![ρ x * Real.cos (θ x), ρ x * Real.sin (θ x)] := by
  first
  | exact _root_.solution
  | (apply _root_.solution <;> assumption)
