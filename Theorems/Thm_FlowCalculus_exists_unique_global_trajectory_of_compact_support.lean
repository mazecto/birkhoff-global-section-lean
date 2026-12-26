import Theorems.Thm_FlowCalculus_uniform_spatial_lipschitz_of_compact_support
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

open Set
open scoped ContDiff Topology NNReal
set_option autoImplicit false


theorem FlowCalculus.exists_unique_global_trajectory_of_compact_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    (X : ℝ → V → V) (hX : ContDiff ℝ ∞ (fun p : ℝ × V => X p.1 p.2))
    (hsupp : ∃ K : Set V, IsCompact K ∧ ∀ t y, y ∉ K → X t y = 0)
    (t₀ : ℝ) (x : V) :
    ∃! γ : ℝ → V, γ t₀ = x ∧ ∀ t, HasDerivAt γ (X t (γ t)) t := by sorry
