import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Realizing a rescaled and exactly perturbed characteristic field by an immersed disk. Let `e` be an immersed disk of radius `ρ` in a strictly star-shaped
level, `1 < r < ρ`, `W > 0` a smooth function, `K` a compact subset of the open ball of radius `r` on which the divergence of `W • charField e` has no
zeros, and `O` an open set containing `e(K)`. There is `ε > 0` such that for every smooth `h` with support in `K` and `|h| < ε` there are an immersed
disk `e'` of radius `r`, equal to `e` near every point off `K`, with `e'(K) ⊆ O`, and injective if `e` is, and a function `g`, positive on the ball of
radius `r`, with `charField e' = g • (W • charField e + (∂ₜh, -∂ₛh))` on that ball. -/
theorem exists_immersedDisk_smul_charField_add (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (W : ℂ → ℝ) (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) (K : Set ℂ) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r)
    (hdiv : ∀ z ∈ K, (fderiv ℝ (fun w => W w • charField e w) z 1).re +
      (fderiv ℝ (fun w => W w • charField e w) z Complex.I).im ≠ 0)
    (O : Set (V 1)) (hO : IsOpen O) (heO : MapsTo e K O) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ (e' : ℂ → V 1) (g : ℂ → ℝ), IsImmersedDisk H e' r ∧
        (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r)) ∧ MapsTo e' K O ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
        ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧
          charField e' z = g z • (W z • charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) := by
  sorry

end FiniteEnergyPlane
