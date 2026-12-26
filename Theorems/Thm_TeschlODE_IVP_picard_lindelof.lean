import Mathlib
import Definitions.Def_TeschlODE_IVP_IsSolutionOn
import Definitions.Def_TeschlODE_IVP_LocallyLipschitzSecond

namespace TeschlODE.IVP

theorem picard_lindelof {n : ℕ} (U : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (f : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : ContinuousOn f U)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (h₀ : (t₀, x₀) ∈ U)
    (hLip : LocallyLipschitzSecond U f) :
    -- local existence on an open interval around `t₀`
    (∃ ε : ℝ, 0 < ε ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x t₀ = x₀ ∧
      IsSolutionOn U f (Set.Ioo (t₀ - ε) (t₀ + ε)) x) ∧
    -- uniqueness on every interval containing `t₀`
    (∀ I : Set ℝ, I.OrdConnected → t₀ ∈ I →
      ∀ x y : ℝ → EuclideanSpace ℝ (Fin n), x t₀ = x₀ → y t₀ = x₀ →
        IsSolutionOn U f I x → IsSolutionOn U f I y → Set.EqOn x y I) ∧
    -- existence time `T₀ = min {T, δ / M}` forward in time
    (∀ T δ M : ℝ, 0 < T → 0 < δ →
      Set.Icc t₀ (t₀ + T) ×ˢ Metric.closedBall x₀ δ ⊆ U →
      IsGreatest ((fun p => ‖f p‖) '' (Set.Icc t₀ (t₀ + T) ×ˢ Metric.closedBall x₀ δ)) M →
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x t₀ = x₀ ∧
        IsSolutionOn (Set.Icc t₀ (t₀ + T) ×ˢ Metric.closedBall x₀ δ) f
          (Set.Icc t₀ (t₀ + (if M = 0 then T else min T (δ / M)))) x) ∧
    -- and backward in time
    (∀ T δ M : ℝ, 0 < T → 0 < δ →
      Set.Icc (t₀ - T) t₀ ×ˢ Metric.closedBall x₀ δ ⊆ U →
      IsGreatest ((fun p => ‖f p‖) '' (Set.Icc (t₀ - T) t₀ ×ˢ Metric.closedBall x₀ δ)) M →
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x t₀ = x₀ ∧
        IsSolutionOn (Set.Icc (t₀ - T) t₀ ×ˢ Metric.closedBall x₀ δ) f
          (Set.Icc (t₀ - (if M = 0 then T else min T (δ / M))) t₀) x) := by sorry

end TeschlODE.IVP
