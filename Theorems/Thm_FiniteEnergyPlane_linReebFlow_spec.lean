import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The linearized Reeb flow along a periodic Reeb orbit `P = (x, T)` exists and is unique. It
maps `ξ_{x(0)}` into `ξ_{x(τ)}`, preserves `ω₀` on `ξ_{x(0)}`, and satisfies
`Φ(τ + T) = Φ(τ) ∘ Φ(T)`. -/
theorem linReebFlow_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) :
    (∃! Φ : ℝ → V n →L[ℝ] V n, IsLinReebFlow P Φ) ∧
      ∀ Φ : ℝ → V n →L[ℝ] V n, IsLinReebFlow P Φ →
        (∀ τ : ℝ, ∀ v w : V n, IsInXi H (P.x 0) v → IsInXi H (P.x 0) w →
          IsInXi H (P.x τ) (Φ τ v) ∧ omega0 (Φ τ v) (Φ τ w) = omega0 v w) ∧
        ∀ τ : ℝ, Φ (τ + P.T) = (Φ τ).comp (Φ P.T) := by
  sorry

end FiniteEnergyPlane
