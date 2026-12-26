import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Exponential convergence with constants independent of the curve and of `J`. Let `P = (x, T)` be a
nondegenerate periodic Reeb orbit and `m > 0`, `B` real. There are `θ, μ > 0` and `K` such that for every `J` with
`m ‖y‖² ≤ ω₀(y, J y)` and `‖J y‖ ≤ B ‖y‖` on `ξ` over `S`, every `s₀` and every smooth `v = (a, w)` on `(s₀, ∞) × ℝ`,
`1`-periodic in `t`, with values in `ℝ × S`, satisfying `∂ₛa = λ_w(∂ₜw)`, `∂ₜa = -λ_w(∂ₛw)`, `π∂ₛw + J(w)π∂ₜw = 0`, with
derivatives of orders `1, 2, 3` bounded by `B` and with every slice `θ`-close in `C¹` to some `t ↦ x(-Tt + c)`,
one has `‖∂ₛv - (-T, 0)‖, ‖∂ₜv - (0, -T R(w))‖ ≤ K e^{-μ(s - s₀)}`. -/
theorem exists_uniform_expDecay_fderiv_sub_trivialCylinder {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) (m B : ℝ)
    (hm : 0 < m) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, ∀ J : V n → V n →L[ℝ] V n,
      (∀ x ∈ energySurface H, ∀ y : V n, IsInXi H x y →
        m * ‖y‖ ^ 2 ≤ omega0 y (J x y) ∧ ‖J x y‖ ≤ B * ‖y‖) →
      ∀ (s₀ : ℝ) (v : ℝ × ℝ → ℝ × V n), ContDiffOn ℝ ∞ v (Ioi s₀ ×ˢ univ) →
      (∀ s > s₀, ∀ t : ℝ, v (s, t + 1) = v (s, t) ∧ H (v (s, t)).2 = 1 ∧
        (fderiv ℝ v (s, t) (1, 0)).1 = liouville (v (s, t)).2 (fderiv ℝ v (s, t) (0, 1)).2 ∧
        (fderiv ℝ v (s, t) (0, 1)).1 = -liouville (v (s, t)).2 (fderiv ℝ v (s, t) (1, 0)).2 ∧
        piXi H (v (s, t)).2 (fderiv ℝ v (s, t) (1, 0)).2 +
          J (v (s, t)).2 (piXi H (v (s, t)).2 (fderiv ℝ v (s, t) (0, 1)).2) = 0 ∧
        ∀ k ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ k v (s, t)‖ ≤ B) →
      (∀ s > s₀, ∃ c : ℝ, ∀ t : ℝ, ‖(v (s, t)).2 - P.x (-P.T * t + c)‖ ≤ θ ∧
        ‖(fderiv ℝ v (s, t) (0, 1)).2 - (-P.T) • reeb H (P.x (-P.T * t + c))‖ ≤ θ) →
      ∀ s > s₀, ∀ t : ℝ,
        ‖fderiv ℝ v (s, t) (1, 0) - (-P.T, 0)‖ ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        ‖fderiv ℝ v (s, t) (0, 1) - (0, (-P.T) • reeb H (v (s, t)).2)‖ ≤
          K * Real.exp (-(μ * (s - s₀))) := by
  sorry

end FiniteEnergyPlane
