import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Laplacian Metric

/-- Hopf's boundary point lemma on a disk in `ℂ`. Let `f : ℂ → ℝ` be continuous on the closed disk
`D̄ = closedBall c R` (`R > 0`), `C²` with `Δf ≥ 0` on the open disk `D`, and let `ζ ∈ ∂D` be a point
with `f < f ζ` on `D`. If `f` has derivative `f'` at `ζ` within `D̄`, then the outward normal
derivative is positive: `f'(ζ - c) > 0`. -/
theorem hopf_lemma_disk {c ζ : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ} {f' : ℂ →L[ℝ] ℝ}
    (hcont : ContinuousOn f (closedBall c R)) (hf : ContDiffOn ℝ 2 f (ball c R))
    (hΔ : ∀ z ∈ ball c R, 0 ≤ Δ f z) (hlt : ∀ z ∈ ball c R, f z < f ζ)
    (hζ : ζ ∈ sphere c R) (hd : HasFDerivWithinAt f f' (closedBall c R) ζ) :
    0 < f' (ζ - c) := by
  sorry

end FiniteEnergyPlane
