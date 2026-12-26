import Definitions.Def_FiniteEnergyPlane_OpenBook
import Definitions.Def_HryniewiczCriterion_Basic
import Theorems.Thm_FiniteEnergyPlane_exists_pos_lt_period_gap
import Theorems.Thm_FiniteEnergyPlane_exists_fastPlane_open_book
import Theorems.Thm_FiniteEnergyPlane_isSeqCompact_embeddedFastPlaneSet
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_planeOpenBook_of_embedded_fastPlane_aux (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ P : ReebOrbit H, (∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3) →
    (∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ ∃ u₀ : ℂ → V 1,
      IsFastPlane H J u₀ ∧ IsNondegenerateEnd H u₀ cylInf P 1 ∧ IsEmbeddedPlane u₀) →
    ∀ l : ℕ, 1 ≤ l → ∃ (J : V 1 → V 1 →L[ℝ] V 1) (U : ℝ × ℂ → V 1),
      IsCompatibleXiStructure H J ∧ IsPlaneOpenBook H J P l U := by
  intro H P hP ⟨J, hJ, u₀, h₁, h₂, h₃⟩ l hl
  have hH : IsStrictlyStarShapedLevel H := (periodicOrbit_bridge H₀).1.2 hH₀
  obtain ⟨γ, hγ, hγ₁, hγ₂⟩ := exists_pos_lt_period_gap H hH P.T (fun Q hQ => (hP Q hQ).1)
  obtain ⟨U, hU, -⟩ := exists_fastPlane_open_book H₀ hH₀ J hJ P (hP P le_rfl).2
    (fun Q hQ => (hP Q hQ).1) γ hγ hγ₁ hγ₂
    (fun K hK hK₀ hKP => isSeqCompact_embeddedFastPlaneSet H hH J hJ P hP γ hγ hγ₁ hγ₂ K hK hK₀ hKP)
    u₀ h₁ h₂ h₃ l hl
  exact ⟨J, U, hJ, hU⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ P : ReebOrbit H, (∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3) →
    (∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ ∃ u₀ : ℂ → V 1,
      IsFastPlane H J u₀ ∧ IsNondegenerateEnd H u₀ cylInf P 1 ∧ IsEmbeddedPlane u₀) →
    ∀ l : ℕ, 1 ≤ l → ∃ (J : V 1 → V 1 →L[ℝ] V 1) (U : ℝ × ℂ → V 1),
      IsCompatibleXiStructure H J ∧ IsPlaneOpenBook H J P l U :=
  FiniteEnergyPlane.exists_planeOpenBook_of_embedded_fastPlane_aux H₀ hH₀
