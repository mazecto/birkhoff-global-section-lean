import Definitions.Def_FredholmBanach_Setting
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Basic

namespace FredholmBanach

open Topology

/-- Local form of the Sard–Smale statement for negative index. Let `Λ`, `E`, `Z` be real Banach
spaces, `U ⊆ Λ × E` open and `F : Λ × E → Z` of class `C¹` on `U`. Let `q ∈ U` be a zero of `F` at
which `DF(q)` is onto and the partial derivative `D_x F(q) : E → Z` is Fredholm of negative index.
Then `q` has a neighbourhood `W` such that the parameters `p` of all zeros `(p, x) ∈ W ∩ U` of `F`
lie in a closed subset of `Λ` with empty interior. -/
theorem exists_nhds_isClosed_interior_eq_empty_of_index_neg
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (U : Set (Λ × E)) (hU : IsOpen U) (F : Λ × E → Z) (hF : ContDiffOn ℝ 1 F U)
    (q : Λ × E) (hqU : q ∈ U) (hq : F q = 0)
    (hrange : (fderiv ℝ F q).range = ⊤)
    (hfred : ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm)
    (hind : index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) :
    ∃ W ∈ 𝓝 q, ∃ T : Set Λ, IsClosed T ∧ interior T = ∅ ∧
      ∀ w ∈ W, w ∈ U → F w = 0 → w.1 ∈ T := by
  sorry

end FredholmBanach
