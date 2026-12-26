import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Rotating the characteristic field near a compact set. Let `e` immerse the disk of radius `ρ` into a strictly star-shaped level, `1 < r < ρ`, and `C` a compact subset of the
ball of radius `r` without zeros of `charField e`. For cut-off functions `ζ` with support near `C` and `ε > 0` there are `κ > 0` and an immersed disk `e'` of radius `r`,
`ε`-close to `e`, equal to `e` off the support of `ζ`, and injective if `e` is, whose characteristic field is `ε`-close to that of `e` and rotated from it in the direction
given by the sign of `ζ`. At points of `C` with `ζ = 0` and `dζ(V) = 0` the field `V` is unchanged and its divergence changes by `κ G dζ(i V)`, `G > 0`. -/
theorem exists_immersedDisk_rotate_charField (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (C : Set ℂ) (hC : IsCompact C) (hCr : C ⊆ ball 0 r) (hC0 : ∀ z ∈ C, charField e z ≠ 0) :
    ∃ N, IsOpen N ∧ C ⊆ N ∧ ∀ ζ : ℂ → ℝ, ContDiff ℝ ∞ ζ → IsCompact (tsupport ζ) → tsupport ζ ⊆ ball 0 r → tsupport ζ ⊆ N → ∀ ε > 0,
      ∃ κ > 0, ∃ e' : ℂ → V 1, IsImmersedDisk H e' r ∧ (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r)) ∧ (∀ z ∉ tsupport ζ, e' =ᶠ[𝓝 z] e) ∧
        (∀ z, ‖e' z - e z‖ ≤ ε) ∧ (∀ z, ‖charField e' z - charField e z‖ ≤ ε) ∧
        (∀ z ∈ C, ζ z = 0 → fderiv ℝ ζ z (charField e z) = 0 → charField e' z = charField e z ∧
          ∃ G > 0, (fderiv ℝ (charField e') z 1).re + (fderiv ℝ (charField e') z Complex.I).im =
            (fderiv ℝ (charField e) z 1).re + (fderiv ℝ (charField e) z Complex.I).im +
              κ * G * fderiv ℝ ζ z (Complex.I * charField e z)) ∧
        ∀ z, ((charField e' z).re * (charField e z).im - (charField e' z).im * (charField e z).re) * ζ z ≤ 0 := by
  sorry

end FiniteEnergyPlane
