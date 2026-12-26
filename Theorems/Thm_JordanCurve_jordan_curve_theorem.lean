import Definitions.Def_Schoenflies_Jordan
import Definitions.Def_Schoenflies_SquareCycle
import Theorems.Thm_JordanCurve_circle_embedding_is_schoenflies_jordan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Bornology.Basic

section


private theorem solution
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    ∃ inside outside : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen inside ∧ IsOpen outside ∧
      IsConnected inside ∧ IsConnected outside ∧
      Bornology.IsBounded inside ∧ ¬ Bornology.IsBounded outside ∧
      Disjoint inside outside ∧
      inside ∪ outside = (Set.range γ)ᶜ ∧
      frontier inside = Set.range γ ∧
      frontier outside = Set.range γ := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Set.range γ
  have hCurve : Schoenflies.IsJordanCurve C :=
    JordanCurve.circle_embedding_is_schoenflies_jordan γ hγ hinj
  have hSep : Schoenflies.IsSeparating C :=
    Schoenflies.IsJordanCurve.isSeparating
      (fun A hA => Schoenflies.isConnected_compl_arc hA Schoenflies.squaresTwoConnected)
      hCurve
  refine ⟨Schoenflies.inside C, Schoenflies.outside C,
    hSep.isOpen_inside, hSep.isOpen_outside,
    hSep.isConnected_inside, hSep.isConnected_outside,
    hSep.isBounded_inside, hSep.not_isBounded_outside, ?_,
    Schoenflies.inside_union_outside C, hSep.frontier_inside,
    hSep.frontier_outside⟩
  exact Set.disjoint_left.mpr (fun x hi ho => ho.2 hi.2)

end

namespace JordanCurve

theorem jordan_curve_theorem
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    ∃ inside outside : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen inside ∧ IsOpen outside ∧
      IsConnected inside ∧ IsConnected outside ∧
      Bornology.IsBounded inside ∧ ¬ Bornology.IsBounded outside ∧
      Disjoint inside outside ∧
      inside ∪ outside = (Set.range γ)ᶜ ∧
      frontier inside = Set.range γ ∧
      frontier outside = Set.range γ := by
  first
  | exact _root_.solution γ hγ hinj
  | (apply _root_.solution <;> assumption)

end JordanCurve
