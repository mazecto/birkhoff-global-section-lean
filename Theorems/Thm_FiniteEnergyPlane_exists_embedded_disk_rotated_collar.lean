import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A disk `e` in `S` can be changed in a thin collar so that, close to the unit circle, it leaves its boundary
in the direction obtained from the inward direction by the rotation `Θ` towards the transverse field `N`. The
new disk is embedded, has almost the same area and has no new zeros of the characteristic field. -/
theorem exists_embedded_disk_rotated_collar (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e N : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
    (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0)
    (hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (hind : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ (v : ℂ) (s : ℝ),
      fderiv ℝ e ζ v + s • N ζ = 0 → v = 0 ∧ s = 0)
    (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) (r₀ : ℝ) (hr₀ : r₀ < 1) (η : ℝ) (hη : 0 < η)
    (harea : diskArea e < ⊤) :
    ∃ (f : ℂ → V 1) (q₀ : ℝ), 0 < q₀ ∧ ContDiff ℝ ∞ f ∧
      Set.MapsTo f (closedBall 0 1) (energySurface H) ∧ Set.InjOn f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) ∧
      (∀ z, ‖z‖ ≤ r₀ → f =ᶠ[𝓝 z] e) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f =ᶠ[𝓝 z] e ∨
        0 < liouville (f z) (fderiv ℝ f z (Complex.I * z))) ∧
      Set.EqOn f e (sphere 0 1) ∧ diskArea f < diskArea e + ENNReal.ofReal η ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℝ, 0 ≤ q → q ≤ q₀ → f ((1 - q) • u) =
        proj H (e ((1 - q * Real.cos (Θ u)) • u) +
          (q * Real.sin (Θ u)) • N ((1 - q * Real.cos (Θ u)) • u))) ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∀ p : ℂ × ℝ, ‖p - (u, 0)‖ ≤ q₀ →
        ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => proj H (e p.1 + p.2 • N p.1)) p ∧
          H (proj H (e p.1 + p.2 • N p.1)) = 1) := by
  sorry

end FiniteEnergyPlane
