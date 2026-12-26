import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- Gutt §2, first fact before Definition 7: every `A ∈ Sp*` is joined inside `Sp*` to
`W⁺` or to `W⁻`. -/
theorem spStar_exists_path_to_W {n : ℕ} (A : Mat n) (hA : A ∈ SpStar n) :
    ∃ χ : C(unitInterval, Mat n), χ 0 = A ∧ (∀ t, χ t ∈ SpStar n) ∧
      (χ 1 = Wplus n ∨ χ 1 = Wminus n) := by sorry

end ConleyZehnder
