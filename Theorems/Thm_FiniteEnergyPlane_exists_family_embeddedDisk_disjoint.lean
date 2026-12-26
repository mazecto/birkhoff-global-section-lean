import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff

/-- Displacing a disk off itself inside `S`. Let `e` embed the disk of radius `ρ` into the strictly star-shaped level `S`, let
`1 < r < ρ`, and let `h` be a smooth function supported in the open disk of radius `r`. There is a family `E t`, `t ∈ ℝ`, of maps
`ℂ → V 1` with `E 0 = e`, jointly smooth near `t = 0`, such that `E t = e` where `h = 0`, with the same derivative where also
`dh = 0`; for `t` near `0`, `E t` embeds the disk of radius `r` into `S`; and for `s, t` near `0`, an equality `E s z = E t w` in
the disk of radius `r` holds only if `z = w` and either `h z = 0` or `s = t`. -/
theorem exists_family_embeddedDisk_disjoint (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (h : ℂ → ℝ) (hh : ContDiff ℝ ∞ h) (hsupp : tsupport h ⊆ ball 0 r) :
    ∃ E : ℝ → ℂ → V 1, E 0 = e ∧ (∀ t z, h z = 0 → E t z = e z) ∧
      (∀ t z, h z = 0 → fderiv ℝ h z = 0 → fderiv ℝ (E t) z = fderiv ℝ e z) ∧
      (∀ z, ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => E p.1 p.2) (0, z)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsEmbeddedDisk H (E t) r) ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
        E p.1 z = E p.2 w → z = w ∧ (h z = 0 ∨ p.1 = p.2) := by
  sorry

end FiniteEnergyPlane
