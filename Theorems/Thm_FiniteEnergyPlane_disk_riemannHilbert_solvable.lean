import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorems 12 and 15. Let `φ` be a smooth loop in `ℂ \ {0}` with winding number `k ≥ 0`
and `A` a smooth real-linear zeroth-order term on the closed unit disk `D`. Consider
`∂ₛw + i ∂ₜw + A w = f` on `D` with the boundary condition `w(e^{2πit}) ∈ ℝ φ(t)`.
(1) For every smooth `f` on `D` there is a smooth solution `w`.
(2) The smooth solutions with `f = 0` form a real vector space (of functions on `D`) of dimension `2k + 1`.
(3) If `k = 0`, a solution with `f = 0` that has a zero in `D` vanishes identically on `D`. -/
theorem disk_riemannHilbert_solvable (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A (closedBall 0 1))
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ) (hk : HasLoopWind φ k) :
    let Sol : (ℂ → ℂ) → (ℂ → ℂ) → Prop := fun f w =>
      ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = f z) ∧
      ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t
    (∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (closedBall 0 1) → ∃ w, Sol f w) ∧
      (∃ b : Fin (2 * k + 1) → ℂ → ℂ, (∀ i, Sol 0 (b i)) ∧ ∀ w, Sol 0 w →
        ∃! a : Fin (2 * k + 1) → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, w z = ∑ i, a i • b i z) ∧
      (k = 0 → ∀ w, Sol 0 w → (∃ z ∈ closedBall (0 : ℂ) 1, w z = 0) →
        ∀ z ∈ closedBall (0 : ℂ) 1, w z = 0) := by
  sorry

end FiniteEnergyPlane
