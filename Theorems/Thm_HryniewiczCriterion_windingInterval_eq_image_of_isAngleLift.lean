import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open HryniewiczCriterion

/-- If for every `s` the function `θ s` is an angle lift of `t ↦ φ(t) e^{is}` starting at `s`, then
the winding interval of `φ` is the image of `s ↦ (θ s 1 - s) / 2π` on `[0, 2π]`. -/
theorem HryniewiczCriterion.windingInterval_eq_image_of_isAngleLift
    (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ → ℝ → ℝ) (hθ : ∀ s, IsAngleLift φ s (θ s)) :
    windingInterval φ =
      (fun s => (θ s 1 - s) / (2 * Real.pi)) '' Set.Icc 0 (2 * Real.pi) := by sorry
