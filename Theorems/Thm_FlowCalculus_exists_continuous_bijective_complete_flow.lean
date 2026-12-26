import Theorems.Thm_FlowCalculus_uniform_spatial_lipschitz_of_compact_support
import Theorems.Thm_FlowCalculus_exists_unique_global_trajectory_of_compact_support
import Mathlib.Tactic.Linarith

open Set Function Metric
open scoped ContDiff Topology NNReal
set_option autoImplicit false


theorem FlowCalculus.exists_continuous_bijective_complete_flow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    (X : ℝ → V → V) (hX : ContDiff ℝ ∞ (fun p : ℝ × V => X p.1 p.2))
    (hsupp : ∃ K : Set V, IsCompact K ∧ ∀ t y, y ∉ K → X t y = 0) :
    ∃ ψ : ℝ → V → V, Continuous (fun p : ℝ × V => ψ p.1 p.2) ∧ (∀ y, ContDiff ℝ ∞ (fun t => ψ t y)) ∧ (∀ y, ψ 0 y = y) ∧ (∀ t, Function.Bijective (ψ t)) ∧
      ∀ t y, HasDerivAt (fun s => ψ s y) (X t (ψ t y)) t := by sorry
