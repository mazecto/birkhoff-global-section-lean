import Mathlib

open Set

namespace CurveTheory

/-- On an interval where `z' = g z` with `g` continuous and `Im g ≥ m > 0`, the angle and the time are increasing functions of each other, with
derivatives `Im g` and `1 / Im g`. -/
theorem exists_angle_time_change {t₁ m θ₀ : ℝ} (ht : 0 ≤ t₁) (hm : 0 < m) {z g : ℝ → ℂ} (cg : ContinuousOn g (Icc 0 t₁))
    (hg : ∀ t ∈ Icc 0 t₁, m ≤ (g t).im) (dz : ∀ t ∈ Icc 0 t₁, HasDerivAt z (g t * z t) t) :
    ∃ θ τ : ℝ → ℝ, Continuous θ ∧ Continuous τ ∧ StrictMono θ ∧ StrictMono τ ∧ θ 0 = θ₀ ∧ (∀ u, θ (τ u) = u) ∧ (∀ t, τ (θ t) = t) ∧
      θ₀ + m * t₁ ≤ θ t₁ ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt τ (g t).im⁻¹ (θ t)) ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt θ (g t).im t) ∧
      ∃ R : ℝ → ℝ, (∀ t, 0 < R t) ∧ ∀ t ∈ Icc 0 t₁, z t = R t * Complex.exp (((θ t - θ₀ : ℝ) : ℂ) * Complex.I) * z 0 := by sorry

end CurveTheory
