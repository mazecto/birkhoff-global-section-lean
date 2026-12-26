import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let a closed leaf of `e` bound the domain `Ω ∋ z₀`, as in `IsClosedLeafDisk`. On `Ω \ {z₀}` there are a smooth map `Θ` to the unit circle whose differential is a positive multiple of
`e*λ₀` and a continuous function `h` such that `(Θ, h)` is injective. `Θ` maps loops in `Ω` of winding number one around `z₀` to loops of winding number one, and each
set `{h ≥ m}` is the trace on `Ω \ {z₀}` of a compact subset of `closure Ω` not containing `z₀`. Curves in `closure Ω` are tangent to the characteristic field where they are not in `Ω`. -/
theorem exists_leafLabel_of_isClosedLeafDisk (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (Θ : ℂ → ℂ) (g h : ℂ → ℝ), ContDiffOn ℝ ∞ Θ (Ω \ {z₀}) ∧ ContinuousOn h (Ω \ {z₀}) ∧
      (∀ z ∈ Ω \ {z₀}, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
        ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z) ∧
      (∀ z ∈ Ω \ {z₀}, ∀ z' ∈ Ω \ {z₀}, Θ z = Θ z' → h z = h z' → z = z') ∧
      (∀ c : ℝ → ℂ, (∀ t, c t ∈ Ω) → HasLoopWind (fun t => c t - z₀) 1 →
        HasLoopWind (fun t => Θ (c t)) 1) ∧
      (∀ m : ℝ, ∃ K ⊆ closure Ω, IsCompact K ∧ z₀ ∉ K ∧ ∀ z ∈ Ω \ {z₀}, z ∈ K ↔ m ≤ h z) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) := by
  sorry

end FiniteEnergyPlane
