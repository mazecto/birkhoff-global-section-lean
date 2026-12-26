import Definitions.Def_FiniteEnergyPlane_OpenBook
import Definitions.Def_HryniewiczCriterion_Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `P` be a periodic Reeb orbit on a strictly star-shaped level in `ℝ⁴` such that every periodic orbit of period at
most that of `P` is nondegenerate with Conley–Zehnder index at least `3`. If, for some compatible `J`, there is an embedded fast
finite-energy plane asymptotic to `P`, then for every `l ≥ 1` the level has, for some compatible `J`, a `C^l` open book decomposition
with binding `P` whose pages are projections of such planes. -/
theorem exists_planeOpenBook_of_embedded_fastPlane (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ P : ReebOrbit H, (∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3) →
    (∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ ∃ u₀ : ℂ → V 1,
      IsFastPlane H J u₀ ∧ IsNondegenerateEnd H u₀ cylInf P 1 ∧ IsEmbeddedPlane u₀) →
    ∀ l : ℕ, 1 ≤ l → ∃ (J : V 1 → V 1 →L[ℝ] V 1) (U : ℝ × ℂ → V 1),
      IsCompatibleXiStructure H J ∧ IsPlaneOpenBook H J P l U := by
  sorry

end FiniteEnergyPlane
