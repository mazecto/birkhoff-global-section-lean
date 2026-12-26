import Definitions.Def_FredholmBanach_Setting

namespace FredholmBanach

/-- A bounded linear map `f` from a Banach space `X` to a normed space `Y` is surjective as soon
as every vector `y` of norm at most `1` lies within distance `1 / 2` of the image under `f` of
the closed ball of some fixed radius `C`. -/
theorem surjective_of_approx_preimage {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (f : X →L[𝕜] Y) {C : ℝ} (hf : ∀ y : Y, ‖y‖ ≤ 1 → ∃ x, ‖x‖ ≤ C ∧ ‖f x - y‖ ≤ 1 / 2) :
    Function.Surjective f := by sorry

end FredholmBanach
