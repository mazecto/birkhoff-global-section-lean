import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P` be a periodic Reeb orbit on `S ⊂ ℝ⁴`, `0 < γ` smaller than every period at most `P.T`, and
`K ⊂ V 1 \ {0}` compact. If a sequence `uₖ` in `fastPlaneSet H J P K γ` has gradients uniformly
bounded on every compact subset of `ℂ`, then `inf aₖ` does not tend to `-∞` (`aₖ = aCoord H ∘ uₖ`). -/
theorem not_forall_exists_aCoord_le_of_gradNorm_bounded (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → γ < Q.T)
    (K : Set (V 1)) (hK : IsCompact K) (hK0 : (0 : V 1) ∉ K)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, u k ∈ fastPlaneSet H J P K γ)
    (hgrad : ∀ Kc : Set ℂ, IsCompact Kc → ∃ M : ℝ, ∀ k, ∀ z ∈ Kc, gradNorm H (u k) z ≤ M) :
    ¬ ∀ M : ℝ, ∀ᶠ k in atTop, ∃ z, aCoord H (u k z) ≤ M := by
  sorry

end FiniteEnergyPlane
