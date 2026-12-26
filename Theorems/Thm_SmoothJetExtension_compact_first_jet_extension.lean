import Mathlib
open Set Function
open scoped ContDiff

theorem SmoothJetExtension.compact_first_jet_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Set E) (hC : IsCompact C)
    (h : E → ℝ) (L : E → (E →L[ℝ] ℝ))
    (hloc : ∀ p ∈ C, ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧
        ∀ q ∈ C ∩ U, g q = h q ∧ fderiv ℝ g q = L q) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ p ∈ C, H p = h p ∧ fderiv ℝ H p = L p := by sorry
