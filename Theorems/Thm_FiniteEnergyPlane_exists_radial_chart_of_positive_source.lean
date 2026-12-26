import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Normal form of a planar source under a small exact change (planar part of Hofer (1993), § 4).
Let `X` be a smooth vector field on `ℂ` with a zero at `z₀` whose linearization has trace `a + b` and
determinant `a b` with `a, b > 0`, let `W` be a neighbourhood of `z₀` and `ε > 0`. There are a smooth
`h : ℂ → ℝ` with `|h| < ε` and `h z₀ = 0`, and, writing `Y = X + (∂ₜh, -∂ₛh)`:
* a smooth `Q` and `q > 0` such that `N = {Q ≤ q}` is compact and contained in `W`, `h` is supported
  in `{Q < q}`, `Q z₀ = 0`, and at every point `z ≠ z₀` of `N` both `Q z > 0` and the derivatives of
  `Q` along `X` and along `Y` are positive;
* the linearization of `Y` at `z₀` has trace `a' + b'` and determinant `a' b'` with `a', b' > 0`;
* a smooth map `φ` with `φ 0 = z₀`, injective with positive Jacobian on a disk `ball 0 r` that it
  maps into `W`, and a constant `c > 0` with `Dφ(ζ)(c ζ) = det Dφ(ζ) · Y(φ ζ)` on `ball 0 r`, i.e. the
  field `Y` divided by the Jacobian is the radial field `ζ ↦ c ζ` in the chart `φ`. -/
theorem exists_radial_chart_of_positive_source (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₀ : ℂ)
    (hX0 : X z₀ = 0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (htr : LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) = a + b)
    (hdet : LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) = a * b) (W : Set ℂ) (hW : W ∈ 𝓝 z₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h Q : ℂ → ℝ) (q : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ Q ∧ 0 < q ∧
      IsCompact {z | Q z ≤ q} ∧ {z | Q z ≤ q} ⊆ W ∧ tsupport h ⊆ {z | Q z < q} ∧
      (∀ z, |h z| < ε) ∧ h z₀ = 0 ∧ Q z₀ = 0 ∧
      (∀ z, Q z ≤ q → z ≠ z₀ → 0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧
        0 < fderiv ℝ Q z (X z + (⟨dt h z, -ds h z⟩ : ℂ))) ∧
      (∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧
        LinearMap.trace ℝ ℂ
            (fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ : ℂ →ₗ[ℝ] ℂ) = a' + b' ∧
        LinearMap.det
            (fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ : ℂ →ₗ[ℝ] ℂ) = a' * b') ∧
      ∃ (φ : ℂ → ℂ) (c r : ℝ), 0 < c ∧ 0 < r ∧ ContDiff ℝ ∞ φ ∧ φ 0 = z₀ ∧
        Set.InjOn φ (ball 0 r) ∧ Set.MapsTo φ (ball 0 r) W ∧
        (∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ)) ∧
        ∀ ζ ∈ ball (0 : ℂ) r, fderiv ℝ φ ζ ((c : ℂ) * ζ) =
          LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) •
            (X (φ ζ) + (⟨dt h (φ ζ), -ds h (φ ζ)⟩ : ℂ)) := by
  sorry

end FiniteEnergyPlane
