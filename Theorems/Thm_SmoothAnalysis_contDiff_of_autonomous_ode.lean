import Mathlib

section


open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOC_inv
section
open Set Filter Topology
open scoped ContDiff
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ E] in
/-- Solutions of a smooth autonomous equation are smooth. -/
private theorem contDiff_of_ode {V : E → E} {s : ℝ → E} (hs : ∀ t, HasDerivAt s (V (s t)) t) (hV : ∀ t, ContDiffAt ℝ ∞ V (s t)) : ContDiff ℝ ∞ s := by
  have hd : deriv s = fun t => V (s t) := funext fun t => (hs t).deriv
  have hdiff : Differentiable ℝ s := fun t => (hs t).differentiableAt
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 hdiff.continuous
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h => by simp at h, ?_⟩
    rw [hd]
    exact contDiff_iff_contDiffAt.2 fun t => ((hV t).of_le (by exact_mod_cast le_top)).comp t ih.contDiffAt

end

end BirkhoffGlobalSection.LaunchBound

namespace SmoothAnalysis
end SmoothAnalysis

open SmoothAnalysis

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E} {s : ℝ → E}
    (hs : ∀ t, HasDerivAt s (V (s t)) t) (hV : ∀ t, ContDiffAt ℝ ∞ V (s t)) : ContDiff ℝ ∞ s :=
  BirkhoffGlobalSection.LaunchBound.contDiff_of_ode hs hV

end

open scoped ContDiff

namespace SmoothAnalysis

/-- A solution of `s' = V(s)` defined for all times is smooth if `V` is smooth at every point of the solution. -/
theorem contDiff_of_autonomous_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E} {s : ℝ → E}
    (hs : ∀ t, HasDerivAt s (V (s t)) t) (hV : ∀ t, ContDiffAt ℝ ∞ V (s t)) : ContDiff ℝ ∞ s := by
  first
  | exact _root_.solution hs hV
  | (apply _root_.solution <;> assumption)

end SmoothAnalysis
