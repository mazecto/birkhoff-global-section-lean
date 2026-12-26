import Definitions.Def_FredholmBanach_Setting
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FredholmBanach

/-- The index of a Fredholm operator `T` is at most `n - dim V` if, arbitrarily close to `T`, some
operator `T'` has an extension to `V × E` whose kernel has dimension at most `n`. -/
theorem index_add_finrank_le_of_forall_exists_coprod {V E F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F)
    (hT : T.IsFredholm) (n : ℕ)
    (h : ∀ ε > 0, ∃ (T' : E →L[ℝ] F) (P : V →L[ℝ] F), ‖T' - T‖ < ε ∧
      Module.finrank ℝ (P.coprod T').ker ≤ n) :
    index T + (Module.finrank ℝ V : ℤ) ≤ n := by
  sorry

end FredholmBanach
