import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace

/-- Let `S` be smooth and `1`-periodic in `t`, such that for every `η > 0` and all large `s` the slice
`S(s, ·)` is uniformly `η`-close to some phase shift `S∞(· + c)` of a smooth symmetric loop `S∞`
(the shift `c` may depend on `s`), and such that the first two `s`-derivatives of `S` tend to `0`
uniformly. Let `ζ` be a solution of `∂ₛζ + J₀ ∂ₜζ + S ζ = 0` on a half-cylinder, not identically
zero, with `‖ζ(s, t)‖ ≤ C e^{δ₀ s}` for `s ≥ S₀`. Then the logarithmic growth rate
`⟨ζ, ∂ₛζ⟩_{L²} / ‖ζ‖²_{L²}` of the slices converges to an eigenvalue `μ ≤ δ₀` of
`-J₀ ∂ₜ - S∞`, and along some sequence `σₖ → ∞` the `L²`-normalized slices are uniformly close to
phase shifts `e(· + cₖ)` of one eigenfunction `e` for `μ`. The loop `S∞` may be degenerate. -/
theorem halfCyl_exists_seq_tendsto_eigen_of_shift_close {n : ℕ}
    (S : ℝ × ℝ → CauchyRiemannIndex.Mat n)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (Sinf : ℝ → CauchyRiemannIndex.Mat n) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (hclose : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
      |S (s, t) i j - Sinf (t + c) i j| ≤ η)
    (hds : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
      |iteratedFDeriv ℝ 1 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
      |iteratedFDeriv ℝ 2 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec n) (hζ : IsHalfCylSolution S ζ)
    (hne : ∃ p : ℝ × ℝ, 0 < p.1 ∧ ζ p ≠ 0)
    (C δ₀ S₀ : ℝ) (hgrowth : ∀ s ≥ S₀, ∀ t : ℝ, ‖ζ (s, t)‖ ≤ C * Real.exp (δ₀ * s)) :
    ∃ μ : ℝ, μ ≤ δ₀ ∧ ∃ s₀ > 0, (∀ s ≥ s₀, 0 < ∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2) ∧
      Tendsto (fun s : ℝ => (∫ t in (0:ℝ)..1, ⟪ζ (s, t), fderiv ℝ ζ (s, t) (1, 0)⟫) /
        (∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2)) atTop (𝓝 μ) ∧
      ∃ (σ c : ℕ → ℝ) (e : ℝ → CauchyRiemannIndex.Vec n), Tendsto σ atTop atTop ∧
        IsLoopEigen Sinf μ e ∧ ∀ ε > 0, ∀ᶠ k in atTop, ∀ t : ℝ,
          ‖(Real.sqrt (∫ x in (0:ℝ)..1, ‖ζ (σ k, x)‖ ^ 2))⁻¹ • ζ (σ k, t) - e (t + c k)‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
