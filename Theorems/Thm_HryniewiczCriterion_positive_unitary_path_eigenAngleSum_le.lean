import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff ComplexOrder

theorem HryniewiczCriterion.positive_unitary_path_eigenAngleSum_le {n : Type} [Fintype n] [DecidableEq n]
    (V Q : ℝ → Matrix n n ℂ) (T : ℝ) (hT : 0 < T) (h0 : V 0 = 1)
    (hU : ∀ t ∈ Set.Icc 0 T, star (V t) * V t = 1)
    (hQ : ∀ t ∈ Set.Icc 0 T, (Q t).PosDef)
    (hd : ∀ t ∈ Set.Icc 0 T, ∀ i j : n,
      HasDerivAt (fun s => V s i j) ((Complex.I • (Q t * V t)) i j) t)
    (θ : ℝ → ℝ) (hθ : IsDetAngleLift V T θ) :
    eigenAngleSum (V T) ≤ θ T := by sorry
