import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A planar source and a small exact change that makes its linear part a multiple of the identity.
Let `X` be a smooth vector field on `ℂ` with a zero at `z₀` whose linearization has positive trace and
positive determinant, let `W` be a neighbourhood of `z₀` and `ε > 0`. There are smooth functions `h, Q` on `ℂ`
and `q > 0` such that `N = {Q ≤ q}` is compact and contained in `W`, `h` is supported in `{Q < q}`, `|h| < ε`,
`h z₀ = 0`, `dh(z₀) = 0` and `Q z₀ = 0`. Write `Y = X + (∂ₜh, -∂ₛh)`. At every point `z ≠ z₀` of `N`, `Q z > 0` and the
derivatives of `Q` along `X` and along `Y` are positive. The linearization of `Y` at `z₀` is `τ/2` times the
identity, where `τ` is the trace of the linearization of `X`. -/
theorem exists_exact_change_fderiv_eq_smul_id (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₀ : ℂ) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (W : Set ℂ) (hW : W ∈ 𝓝 z₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h Q : ℂ → ℝ) (q : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ Q ∧ 0 < q ∧
      IsCompact {z | Q z ≤ q} ∧ {z | Q z ≤ q} ⊆ W ∧ tsupport h ⊆ {z | Q z < q} ∧
      (∀ z, |h z| < ε) ∧ h z₀ = 0 ∧ fderiv ℝ h z₀ = 0 ∧ Q z₀ = 0 ∧
      (∀ z, Q z ≤ q → z ≠ z₀ → 0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧
        0 < fderiv ℝ Q z (X z + (⟨dt h z, -ds h z⟩ : ℂ))) ∧
      fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ =
        (LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) / 2) • ContinuousLinearMap.id ℝ ℂ := by
  sorry

end FiniteEnergyPlane
