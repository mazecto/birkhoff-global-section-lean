import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Laplacian

/-- Strong maximum principle in the plane. Let `Ω ⊆ ℂ` be open and connected and let `f : ℂ → ℝ` be
`C²` on `Ω` with nonnegative Laplacian `Δf = ∂ₛ²f + ∂ₜ²f ≥ 0` there. If `f` attains its maximum over
`Ω` at a point `z₀ ∈ Ω`, then `f` is constant on `Ω`. -/
theorem eq_of_isMaxOn_of_laplacian_nonneg {Ω : Set ℂ} {f : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hf : ContDiffOn ℝ 2 f Ω) (hΔ : ∀ z ∈ Ω, 0 ≤ Δ f z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hmax : ∀ z ∈ Ω, f z ≤ f z₀) :
    ∀ z ∈ Ω, f z = f z₀ := by
  sorry

end FiniteEnergyPlane
