import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Invariance of `λ₀` on `ker dH` under a flow that preserves `H`. Let `Φ` be the jointly smooth
flow of a smooth vector field `X` on `V n` with `Φ 0 = id` and `H ∘ Φₜ = H`. Suppose that near
every point of `S = H⁻¹(1)` one has `λ₀(X) = 1`, and that at every `y ∈ S`, `ω₀(X(y), w) = 0` for
all `w ∈ ker dH(y)`. Then for `x ∈ S` and `v ∈ ker dH(x)`,
`λ₀(Φₜ x)(DΦₜ(x) v) = λ₀(x) v` for every `t`. -/
theorem liouville_flow_fderiv_eq {n : ℕ} (H : V n → ℝ) (hH : Differentiable ℝ H)
    (X : V n → V n) (hX : ContDiff ℝ ∞ X) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hlam : ∀ y ∈ energySurface H, ∀ᶠ z in 𝓝 y, liouville z (X z) = 1)
    (hom : ∀ y ∈ energySurface H, ∀ w, fderiv ℝ H y w = 0 → omega0 (X y) w = 0) :
    ∀ t, ∀ x ∈ energySurface H, ∀ v, fderiv ℝ H x v = 0 →
      liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v := by
  sorry

end FiniteEnergyPlane
