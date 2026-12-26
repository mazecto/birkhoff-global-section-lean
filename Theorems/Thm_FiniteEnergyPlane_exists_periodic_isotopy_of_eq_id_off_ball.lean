import Mathlib

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `ψ` be a smooth bijection of the plane with injective derivative at every point which is the
identity outside a ball. There is a smooth family `G θ`, `θ ∈ ℝ`, of diffeomorphisms of the plane,
all equal to the identity outside one ball, with `G 0 = id` and `ψ ∘ G (θ + 1) = G θ`. -/
theorem exists_periodic_isotopy_of_eq_id_off_ball {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hb : Function.Bijective ψ) (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r₀ : ℝ}
    (hr₀ : ∀ z, r₀ ≤ ‖z‖ → ψ z = z) :
    ∃ (G : ℝ × ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ G ∧ (∀ θ z, M ≤ ‖z‖ → G (θ, z) = z) ∧
      (∀ z, G (0, z) = z) ∧ (∀ θ z, ψ (G (θ + 1, z)) = G (θ, z)) ∧
      ∀ θ, Function.Bijective (fun z => G (θ, z)) ∧
        ∀ z, Function.Injective (fderiv ℝ (fun z => G (θ, z)) z) := by
  sorry

end FiniteEnergyPlane
