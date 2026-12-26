import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- A diffeomorphism of the plane that is the identity off a ball is smoothly isotopic to the identity through
diffeomorphisms of the plane that are all the identity off one common ball. -/
theorem exists_smooth_isotopy_of_eq_id_off_ball {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hb : Function.Bijective ψ)
    (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r : ℝ} (hr : ∀ z, r ≤ ‖z‖ → ψ z = z) :
    ∃ (G : ℝ × ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ G ∧ (∀ θ z, M ≤ ‖z‖ → G (θ, z) = z) ∧
      (∀ θ ≤ 0, ∀ z, G (θ, z) = z) ∧ (∀ θ ≥ 1, ∀ z, G (θ, z) = ψ z) ∧
      ∀ θ, Function.Bijective (fun z => G (θ, z)) ∧
        ∀ z, Function.Injective (fderiv ℝ (fun z => G (θ, z)) z) := by
  sorry

end FiniteEnergyPlane
