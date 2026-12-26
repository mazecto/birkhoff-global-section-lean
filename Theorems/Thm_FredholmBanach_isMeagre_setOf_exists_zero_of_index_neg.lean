import Definitions.Def_FredholmBanach_Setting
import Mathlib.Topology.GDelta.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Basic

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
  sorry

end FredholmBanach
