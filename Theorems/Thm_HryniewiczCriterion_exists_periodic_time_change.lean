import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.exists_periodic_time_change (m : ℝ → ℝ) (hm : Continuous m) (hpos : ∀ s, 0 < m s) (T : ℝ)
    (hT : 0 < T) (hper : ∀ s, m (s + T) = m s) :
    ∃ (τf σ : ℝ → ℝ) (QT : ℝ), 0 < QT ∧ Continuous τf ∧ Continuous σ ∧ StrictMono τf ∧
      StrictMono σ ∧ (∀ t, τf (σ t) = t) ∧ (∀ s, σ (τf s) = s) ∧ τf 0 = 0 ∧ σ 0 = 0 ∧
      τf T = QT ∧ (∀ t, σ (t + QT) = σ t + T) ∧ ∀ t, HasDerivAt σ (m (σ t))⁻¹ t := by sorry
