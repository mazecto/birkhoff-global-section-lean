import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Ring.Units
open Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem ContinuousMapCalculus.volterra_residual_isInvertible {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : C(Icc (0 : ℝ) 1,V →L[ℝ] V))
    (L : C(Icc (0 : ℝ) 1,V) →L[ℝ] C(Icc (0 : ℝ) 1,V))
    (hL : ∀ γ s, L γ s = ∫ r in 0..(s:ℝ),
      A (projIcc 0 1 zero_le_one r) (γ (projIcc 0 1 zero_le_one r))) :
    (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1,V) - L).IsInvertible := by sorry
