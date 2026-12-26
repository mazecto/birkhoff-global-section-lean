import Definitions.Def_FredholmBanach_Setting
import Mathlib.Topology.GDelta.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Theorems.Thm_FredholmBanach_exists_nhds_isClosed_interior_eq_empty_of_index_neg

section




namespace FredholmBanach

open Topology Set

private theorem isMeagre_setOf_exists_zero_of_index_neg_aux
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (U : Set (Λ × E)) (hU : IsOpen U) (F : Λ × E → Z) (hF : ContDiffOn ℝ 1 F U)
    (hreg : ∀ q ∈ U, F q = 0 →
      (fderiv ℝ F q).range = ⊤ ∧
        ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
        index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) :
    IsMeagre {p : Λ | ∃ x : E, (p, x) ∈ U ∧ F (p, x) = 0} := by
  set Zs := {w : Λ × E | w ∈ U ∧ F w = 0} with hZs
  have loc : ∀ w ∈ Zs, ∃ W ∈ 𝓝 w, ∃ T : Set Λ, IsClosed T ∧ interior T = ∅ ∧
      ∀ w' ∈ W, w' ∈ U → F w' = 0 → w'.1 ∈ T := by
    rintro w ⟨hwU, hw0⟩
    obtain ⟨h1, h2, h3⟩ := hreg w hwU hw0
    exact exists_nhds_isClosed_interior_eq_empty_of_index_neg U hU F hF w hwU hw0 h1 h2 h3
  choose! Wf hW Tf hTc hTi hT using loc
  obtain ⟨t, htZ, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := Zs) (f := Wf)
    (fun w hw => mem_nhdsWithin_of_mem_nhds (hW w hw))
  refine IsMeagre.mono ?_ (isMeagre_biUnion htc
    (fun w hw => ((hTc w (htZ hw)).isNowhereDense_iff.2 (hTi w (htZ hw))).isMeagre))
  rintro p ⟨x, hxU, hx0⟩
  have hmem : (p, x) ∈ Zs := ⟨hxU, hx0⟩
  obtain ⟨w, hwt, hwW⟩ := mem_iUnion₂.1 (hcov hmem)
  exact mem_iUnion₂.2 ⟨w, hwt, hT w (htZ hwt) (p, x) hwW hxU hx0⟩

end FredholmBanach

open FredholmBanach

open Topology

private theorem solution
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (U : Set (Λ × E)) (hU : IsOpen U) (F : Λ × E → Z) (hF : ContDiffOn ℝ 1 F U)
    (hreg : ∀ q ∈ U, F q = 0 →
      (fderiv ℝ F q).range = ⊤ ∧
        ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
        index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) :
    IsMeagre {p : Λ | ∃ x : E, (p, x) ∈ U ∧ F (p, x) = 0} :=
  isMeagre_setOf_exists_zero_of_index_neg_aux U hU F hF hreg

end

namespace FredholmBanach

open Topology

/-- Sard–Smale for negative index (Smale 1965, Theorem 1.3, in the case of negative index). Let
`Λ`, `E`, `Z` be real Banach spaces with `Λ` and `E` separable, `U ⊆ Λ × E` open and `F : Λ × E → Z`
of class `C¹` on `U`. Suppose that at every zero `(p, x) ∈ U` of `F` the derivative `DF(p, x)` is
onto and the partial derivative `D_x F(p, x) : E → Z` is Fredholm of negative index. Then the set of
parameters `p` for which `F(p, ·)` has a zero in `U` is meagre in `Λ`. -/
theorem isMeagre_setOf_exists_zero_of_index_neg
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (U : Set (Λ × E)) (hU : IsOpen U) (F : Λ × E → Z) (hF : ContDiffOn ℝ 1 F U)
    (hreg : ∀ q ∈ U, F q = 0 →
      (fderiv ℝ F q).range = ⊤ ∧
        ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
        index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) :
    IsMeagre {p : Λ | ∃ x : E, (p, x) ∈ U ∧ F (p, x) = 0} := by
  first
  | exact _root_.solution U hU F hF hreg
  | (apply _root_.solution <;> assumption)

end FredholmBanach
