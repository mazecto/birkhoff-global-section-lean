import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Making a closed curve a leaf. Let `Z` be a smooth planar field and `c` a smooth embedded `1`-periodic curve bounding `Ω`, such that the flux density of `Z` across
`c` has integral zero and partial integrals less than `ε`, and `Z` is a positive multiple of `c'` where that density vanishes. In every neighbourhood `N` of the curve
there is `h` with support in `N` and `|h| < 8 ε` such that `Z + (∂ₜh, -∂ₛh)` is a positive multiple of `c'` along `c` and has no zeros in `Ω ∩ supp h`. -/
theorem exists_exact_change_closed_curve_leaf (Z : ℂ → ℂ) (hZ : ContDiff ℝ ∞ Z) (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t)
    (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n) (hc' : ∀ t, deriv c t ≠ 0)
    (h0 : ∫ t in (0 : ℝ)..1, ((Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re) = 0)
    (hT : ∀ t, (Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re = 0 → ∃ μ : ℝ, 0 < μ ∧ Z (c t) = μ • deriv c t)
    (ε : ℝ) (hε : 0 < ε) (hosc : ∀ s ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..s, ((Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re)| < ε)
    (N : Set ℂ) (hN : IsOpen N) (hcN : range c ⊆ N) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩf : frontier Ω = range c) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ N ∧ (∀ z, |h z| < 8 * ε) ∧
      (∀ t, ∃ μ : ℝ, 0 < μ ∧ Z (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
      ∀ z ∈ Ω, z ∈ tsupport h → Z z + (⟨dt h z, -ds h z⟩ : ℂ) ≠ 0 := by
  sorry

end FiniteEnergyPlane
