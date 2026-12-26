import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `S` be smooth and `1`-periodic in `t`, with values in `2 × 2` matrices, such that for every
`η > 0` and all large `s` the slice `S(s, ·)` is uniformly `η`-close to some phase shift
`S∞(· + c)` of a smooth symmetric loop `S∞` (the shift `c` may depend on `s`), and such that the
first two `s`-derivatives of `S` tend to `0` uniformly. Let `ζ` be a solution of
`∂ₛζ + J₀ ∂ₜζ + S ζ = 0` that tends to `0` uniformly. Suppose that for some integer `k` every
eigenfunction of `-J₀ ∂ₜ - S∞` with eigenvalue `μ ≥ 0` has winding number greater than `k`, and
that for large `s` every slice `ζ(s, ·)` without zeros has winding number `k`. Then `ζ` decays
exponentially. The loop `S∞` may be degenerate. -/
theorem halfCyl_exp_decay_of_hasLoopWind_lt
    (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (hclose : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
      |S (s, t) i j - Sinf (t + c) i j| ≤ η)
    (hds : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
      |iteratedFDeriv ℝ 1 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
      |iteratedFDeriv ℝ 2 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (hζ : IsHalfCylSolution S ζ)
    (hζ0 : TendstoZeroUnif ζ) (k : ℤ)
    (heig : ∀ μ ≥ 0, ∀ e, IsLoopEigen Sinf μ e →
      ∃ k' > k, HasLoopWind (fun t => vecToC (e t)) k')
    (hwind : ∃ s₁ : ℝ, ∀ s ≥ s₁, (∀ t : ℝ, ζ (s, t) ≠ 0) →
      HasLoopWind (fun t => vecToC (ζ (s, t))) k) :
    ∃ δ > 0, ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖ζ (s, t)‖ ≤ C * Real.exp (-(δ * s)) := by
  sorry

end FiniteEnergyPlane
