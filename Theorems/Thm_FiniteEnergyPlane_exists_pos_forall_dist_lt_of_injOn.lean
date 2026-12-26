import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric

private theorem exists_pos_forall_dist_lt_of_injOn_aux {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K)
    (x : X) (hx : x ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ w ∈ K, dist (f w) (f x) < η → dist w x < ε := by
  set T : Set X := K \ ball x ε with hT
  have hTc : IsCompact T := hK.diff isOpen_ball
  rcases T.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun w hw _ => ?_⟩
    by_contra hc
    have : w ∈ T := ⟨hw, fun hb => hc (mem_ball.1 hb)⟩
    rw [h] at this
    exact this
  · have hg : ContinuousOn (fun w => dist (f w) (f x)) T :=
      (continuous_id.dist continuous_const : Continuous fun y : Y => dist y (f x)).comp_continuousOn
        (hf.mono Set.diff_subset)
    obtain ⟨w₀, hw₀, hmin⟩ := hTc.exists_isMinOn h hg
    have hne : f w₀ ≠ f x := by
      intro heq
      have := hinj hw₀.1 hx heq
      apply hw₀.2
      rw [this]
      exact mem_ball_self hε
    refine ⟨dist (f w₀) (f x), dist_pos.2 hne, fun w hw hlt => ?_⟩
    by_contra hc
    have hwT : w ∈ T := ⟨hw, fun hb => hc (mem_ball.1 hb)⟩
    have := hmin hwT
    simp only [Set.mem_setOf_eq] at this
    linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y)
    (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K) (x : X)
    (hx : x ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ w ∈ K, dist (f w) (f x) < η → dist w x < ε :=
  exists_pos_forall_dist_lt_of_injOn_aux f K hK hf hinj x hx ε hε

end

namespace FiniteEnergyPlane

/-- A continuous injective map on a compact set is uniformly invertible near each of its points: for
`x ∈ K` and `ε > 0` there is `η > 0` such that every `w ∈ K` with `dist (f w) (f x) < η` satisfies
`dist w x < ε`. -/
theorem exists_pos_forall_dist_lt_of_injOn {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y)
    (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K) (x : X)
    (hx : x ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ w ∈ K, dist (f w) (f x) < η → dist w x < ε := by
  first
  | exact _root_.solution f K hK hf hinj x hx ε hε
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
