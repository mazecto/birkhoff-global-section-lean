import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_JHolomorphic_contDiffOn_of_isWeakJHolomorphicOn
import Theorems.Thm_JHolomorphic_HasWeakPartialsOn_of_contDiffOn
import Theorems.Thm_JHolomorphic_memLp_of_continuousOn_compact



namespace JHolomorphic

open MeasureTheory
open scoped ContDiff

theorem contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u U) (hhol : IsJHolomorphicOn J U u) (hmaps : Set.MapsTo u U O) :
    ContDiffOn ℝ ∞ u U := by
  have hfc : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU le_rfl
  have hweak : IsWeakJHolomorphicOn 3 J O U u := by
    refine ⟨hu.continuousOn, hmaps, _, _, HasWeakPartialsOn.of_contDiffOn hU hu,
      fun K hKU hK => ⟨?_, ?_, ?_⟩, ?_⟩
    · exact memLp_of_continuousOn_compact hK (hu.continuousOn.mono hKU)
    · exact memLp_of_continuousOn_compact hK ((hfc.clm_apply continuousOn_const).mono hKU)
    · exact memLp_of_continuousOn_compact hK ((hfc.clm_apply continuousOn_const).mono hKU)
    · exact ae_restrict_of_forall_mem hU.measurableSet fun z hz => (hhol z hz).2
  exact contDiffOn_of_isWeakJHolomorphicOn 3 (by norm_num) J O hJ U hU u hweak

end JHolomorphic

open JHolomorphic

open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u U) (hhol : IsJHolomorphicOn J U u) (hmaps : Set.MapsTo u U O) :
    ContDiffOn ℝ ∞ u U :=
  contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one_aux J O hJ U hU u hu hhol hmaps
