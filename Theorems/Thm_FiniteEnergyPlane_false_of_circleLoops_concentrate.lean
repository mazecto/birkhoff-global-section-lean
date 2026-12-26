import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Loops on the unit circle cannot cover a full turn on shrinking arcs while staying normalized. Let
`γ k` be continuous `1`-periodic loops on the unit circle, injective on `[0, 1)`, with
`γ k 0 = q₁`, `γ k (1/4) = q₂`, `γ k (1/2) = q₃` for distinct `q₁, q₂, q₃`. Let `τ k : ℝ → ℝ` be continuous
with `τ k x - τ k 0 → 0` uniformly on every compact interval, and suppose `γ k ∘ τ k → g` uniformly on
compact intervals, where `g` is continuous, circle-valued, locally injective, and attains every point
of the circle except possibly one. This is impossible. -/
theorem false_of_circleLoops_concentrate (γ : ℕ → ℝ → ℂ) (hγc : ∀ k, Continuous (γ k))
    (hγ1 : ∀ k t, ‖γ k t‖ = 1) (hγp : ∀ k, Function.Periodic (γ k) 1)
    (hγi : ∀ k, InjOn (γ k) (Ico 0 1)) (q₁ q₂ q₃ : ℂ) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃)
    (h₁₃ : q₁ ≠ q₃) (hq₁ : ∀ k, γ k 0 = q₁) (hq₂ : ∀ k, γ k (1 / 4) = q₂)
    (hq₃ : ∀ k, γ k (1 / 2) = q₃) (τ : ℕ → ℝ → ℝ) (hτc : ∀ k, Continuous (τ k))
    (hτ : ∀ L δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ x ∈ Icc (-L) L, |τ k x - τ k 0| < δ)
    (g : ℝ → ℂ) (hg : Continuous g) (hg1 : ∀ x, ‖g x‖ = 1)
    (hgl : ∀ x, ∃ ε > 0, InjOn g (ball x ε)) (y₀ : ℂ)
    (hgs : ∀ y : ℂ, ‖y‖ = 1 → y ≠ y₀ → ∃ x, g x = y)
    (hconv : ∀ L : ℝ, TendstoUniformlyOn (fun k x => γ k (τ k x)) g atTop (Icc (-L) L)) :
    False := by
  sorry

end FiniteEnergyPlane
