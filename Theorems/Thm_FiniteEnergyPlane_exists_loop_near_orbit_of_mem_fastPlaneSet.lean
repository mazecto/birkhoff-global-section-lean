import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P` be a periodic Reeb orbit on `S ⊂ ℝ⁴` such that every periodic orbit of period at most
`P.T` is nondegenerate, and let `0 < γ` be smaller than every such period and every difference of two
distinct such periods. For every `ε > 0` there is a radius `ρ₀`, independent of the plane, such that
for every `u ∈ fastPlaneSet H J P K γ` and every `ρ ≥ ρ₀` the loop `t ↦ proj(u(ρ e^{2πit}))` is
uniformly `ε`-close to `t ↦ P.x(P.T t + c)` for some phase `c`. -/
theorem exists_loop_near_orbit_of_mem_fastPlaneSet (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → γ < Q.T)
    (hγ₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ P.T → Q₂.T ≤ P.T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T|)
    (K : Set (V 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ u ∈ fastPlaneSet H J P K γ, ∀ ρ : ℝ, ρ₀ ≤ ρ →
      ∃ c : ℝ, ∀ t : ℝ, ‖loopInS H u (ccwLoop ρ) t - P.x (P.T * t + c)‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
