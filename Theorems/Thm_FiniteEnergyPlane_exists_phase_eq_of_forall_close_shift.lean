import Mathlib

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `x : ℝ → F` be continuous and `T`-periodic with `T > 0`, let `κ : ℝ`, and let `f j → L`
pointwise. Suppose that for every `ε > 0`, for all large `j` some phase shift `t ↦ x(κ t + c)` is
uniformly `ε`-close to `f j`. Then `L` is itself a phase shift: `L t = x(κ t + c)` for some `c`. -/
theorem exists_phase_eq_of_forall_close_shift {F : Type*} [NormedAddCommGroup F] {x : ℝ → F}
    {T : ℝ} (hT : 0 < T) (hx : Continuous x) (hxT : Function.Periodic x T) (κ : ℝ)
    (f : ℕ → ℝ → F) (L : ℝ → F) (hf : ∀ t, Tendsto (fun j => f j t) atTop (𝓝 (L t)))
    (hclose : ∀ ε > 0, ∀ᶠ j in atTop, ∃ c : ℝ, ∀ t : ℝ, ‖f j t - x (κ * t + c)‖ ≤ ε) :
    ∃ c : ℝ, ∀ t : ℝ, L t = x (κ * t + c) := by
  sorry

end FiniteEnergyPlane
