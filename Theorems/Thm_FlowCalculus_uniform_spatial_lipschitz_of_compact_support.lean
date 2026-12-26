import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Congr

open Set
open scoped ContDiff Topology NNReal


theorem FlowCalculus.uniform_spatial_lipschitz_of_compact_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : ℝ → V → V) (hX : ContDiff ℝ ∞ (fun p : ℝ × V => X p.1 p.2))
    (hsupp : ∃ K : Set V, IsCompact K ∧ ∀ t y, y ∉ K → X t y = 0)
    (a b : ℝ) : ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith L (X t) := by sorry
