import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff ComplexOrder

theorem HryniewiczCriterion.graphUnitary4_positive_path (Ŷ S : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hSpos : ∀ t, (S t).PosDef) (h0 : Ŷ 0 = 1)
    (hd : ∀ t : ℝ, ∀ i j : Fin 4, HasDerivAt (fun s => Ŷ s i j) ((symplJ4 * S t * Ŷ t) i j) t) :
    graphUnitary4 (Ŷ 0) = 1 ∧ (∀ t, star (graphUnitary4 (Ŷ t)) * graphUnitary4 (Ŷ t) = 1) ∧
      ∃ Q : ℝ → Matrix (Fin 4) (Fin 4) ℂ, ∀ t, (Q t).PosDef ∧
        ∀ i j : Fin 4, HasDerivAt (fun s => graphUnitary4 (Ŷ s) i j)
          ((Complex.I • (Q t * graphUnitary4 (Ŷ t))) i j) t := by sorry
