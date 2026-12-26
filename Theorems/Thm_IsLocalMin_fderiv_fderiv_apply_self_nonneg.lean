import Mathlib

section


open Filter Topology Set
open scoped ContDiff

private theorem ndg_hessian_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {y : E} (hg : ContDiff ℝ 2 g) (hmin : IsLocalMin g y) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ g) y v v := by
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have hd : ∀ s, HasDerivAt (fun s : ℝ => g (y + s • v)) (fderiv ℝ g (y + s • v) v) s := fun s =>
    (hgd _).hasFDerivAt.comp_hasDerivAt s (hl s)
  have hd1 : deriv (fun s : ℝ => g (y + s • v)) = fun s => fderiv ℝ g (y + s • v) v :=
    funext fun s => (hd s).deriv
  have hd2 : deriv (deriv fun s : ℝ => g (y + s • v)) 0 = fderiv ℝ (fderiv ℝ g) y v v := by
    rw [hd1]
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ g (y + s • v))
        (fderiv ℝ (fderiv ℝ g) (y + (0 : ℝ) • v) v) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hg1 (y + (0 : ℝ) • v)).hasFDerivAt (hl 0)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 := h2.deriv
    rw [zero_smul, add_zero] at h3
    exact h3
  have hm : IsLocalMin (fun s : ℝ => g (y + s • v)) 0 := by
    have ht : Tendsto (fun s : ℝ => y + s • v) (𝓝 0) (𝓝 y) := by
      simpa using (hl 0).continuousAt.tendsto
    simpa [IsLocalMin, IsMinFilter] using ht.eventually hmin
  by_contra hc
  push Not at hc
  have hM := isLocalMax_of_deriv_deriv_neg (hd2 ▸ hc) hm.deriv_eq_zero (hd 0).continuousAt
  have he : (fun s : ℝ => g (y + s • v)) =ᶠ[𝓝 0] fun _ => g (y + (0 : ℝ) • v) := by
    filter_upwards [hm, hM] with s h1 h2 using le_antisymm h2 h1
  have := he.deriv.deriv_eq
  rw [hd2] at this
  simp at this
  linarith

open IsLocalMin

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {y : E} (hg : ContDiff ℝ 2 g) (hmin : IsLocalMin g y) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ g) y v v :=
  ndg_hessian_nonneg hg hmin v

end

open Filter Topology Set
open scoped ContDiff

namespace IsLocalMin

/-- The second derivative of a `C²` function at a local minimum is positive semidefinite. -/
theorem fderiv_fderiv_apply_self_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {y : E} (hg : ContDiff ℝ 2 g) (hmin : IsLocalMin g y) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ g) y v v := by
  first
  | exact _root_.solution hg hmin v
  | (apply _root_.solution <;> assumption)

end IsLocalMin
