import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- A closed leaf around a single source. Let `Φ` be the flow of a smooth compactly supported planar field `X`, and `Ω` the bounded domain whose frontier is an area
contracting closed orbit, without closed orbits in `Ω`. Suppose the zeros in `Ω` are sources with positive divergence or saddles with negative divergence, there is
at least one saddle, and no orbit connects saddles. Then there are a source `a`, a weight `W > 0` and a compact `K ⊆ closure Ω` without `a` on which the divergence of
`W • X` is negative, such that for every `ε > 0` some `h` with support in `K` and `|h| < ε` makes a smooth embedded closed curve in `Ω` a leaf of
`W • X + (∂ₜh, -∂ₛh)`, and `a` is the only zero of this field in the domain bounded by the curve. -/
theorem exists_exact_change_closed_leaf_single_zero (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (p : ℂ) (hp : X p ≠ 0) (T : ℝ) (hT : 0 < T) (hpT : Φ T p = p)
    (hJ : LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ) < 1)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hcl : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x)
    (hz : ∀ z ∈ Ω, X z = 0 →
      (0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ 0 < (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) ∨
      (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im < 0))
    (hno : ∀ y ∈ Ω, X y ≠ 0 → ∀ a ∈ Ω, ∀ b ∈ Ω, X a = 0 → LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → X b = 0 →
      LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 → ¬ (Tendsto (fun t => Φ t y) atBot (𝓝 a) ∧ Tendsto (fun t => Φ t y) atTop (𝓝 b)))
    (q : ℂ) (hq : q ∈ Ω) (hq0 : X q = 0) (hqd : LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0) :
    ∃ a ∈ Ω, X a = 0 ∧ 0 < LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) ∧ ∃ (W : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ W ∧ (∀ z, 0 < W z) ∧
      IsCompact K ∧ K ⊆ closure Ω ∧ a ∉ K ∧
      (∀ z ∈ K, (fderiv ℝ (fun w => W w • X w) z 1).re + (fderiv ℝ (fun w => W w • X w) z Complex.I).im < 0) ∧
      ∀ ε > 0, ∃ (h : ℂ → ℝ) (c : ℝ → ℂ) (Ω' : Set ℂ), ContDiff ℝ ∞ h ∧ tsupport h ⊆ K ∧ (∀ z, |h z| < ε) ∧
        ContDiff ℝ ∞ c ∧ (∀ t, c (t + 1) = c t) ∧ (∀ s t, c s = c t → ∃ n : ℤ, s = t + n) ∧ (∀ t, deriv c t ≠ 0) ∧
        (∀ t, ∃ μ : ℝ, 0 < μ ∧ W (c t) • X (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
        range c ⊆ Ω ∧ IsOpen Ω' ∧ IsConnected Ω' ∧ Ω' ⊆ Ω ∧ frontier Ω' = range c ∧ a ∈ Ω' ∧
        ∀ z ∈ Ω', W z • X z + (⟨dt h z, -ds h z⟩ : ℂ) = 0 → z = a := by
  sorry

end FiniteEnergyPlane
