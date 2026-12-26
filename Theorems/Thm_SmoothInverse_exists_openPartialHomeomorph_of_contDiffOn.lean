import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

section


open scoped ContDiff

/-- **Smooth inverse function theorem on an open set, in Banach spaces.** Let `f` be `C^∞` on an open
subset `U` of a real Banach space `X`, with values in a real normed space `Y`, and suppose that the
derivative of `f` at `x ∈ U` is a continuous linear equivalence. Then `f` restricts to an open partial
homeomorphism `e` whose source contains `x` and lies in `U`, whose inverse is `C^∞` on its target, and
such that the derivative of `f` is a continuous linear equivalence at every point of the source. -/
private theorem solution {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    {U : Set X} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : X} (hx : x ∈ U) (e' : X ≃L[ℝ] Y)
    (he : HasFDerivAt f (e' : X →L[ℝ] Y) x) :
    ∃ e : OpenPartialHomeomorph X Y, ⇑e = f ∧ x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, ∃ L : X ≃L[ℝ] Y, HasFDerivAt f (L : X →L[ℝ] Y) y := by
  classical
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  let e0 := hfx.toOpenPartialHomeomorph f he (by simp)
  have he0 : ⇑e0 = f := hfx.toOpenPartialHomeomorph_coe he (by simp)
  have hx0 : x ∈ e0.source := hfx.mem_toOpenPartialHomeomorph_source he (by simp)
  let S := U ∩ (fderiv ℝ f) ⁻¹' (Set.range ((↑) : (X ≃L[ℝ] Y) → (X →L[ℝ] Y)))
  have hS : IsOpen S :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have hxS : x ∈ S := ⟨hx, e', he.fderiv.symm⟩
  refine ⟨e0.restrOpen S hS, he0, ⟨hx0, hxS⟩, fun y hy => hy.2.1, ?_, ?_⟩
  swap
  · rintro y ⟨-, hyU, L, hL⟩
    refine ⟨L, ?_⟩
    rw [hL]
    exact ((hf.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
  intro y hy
  have hy' := (e0.restrOpen S hS).map_target hy
  obtain ⟨hyU, L, hL⟩ := hy'.2
  have hd : HasFDerivAt f (L : X →L[ℝ] Y) ((e0.restrOpen S hS).symm y) := by
    rw [hL]
    exact ((hf.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
  refine (OpenPartialHomeomorph.contDiffAt_symm _ hy (f₀' := L) ?_ ?_).contDiffWithinAt
  · change HasFDerivAt e0 _ _; rw [he0]; exact hd
  · change ContDiffAt ℝ ∞ e0 _; rw [he0]; exact hf.contDiffAt (hU.mem_nhds hyU)

end

namespace SmoothInverse

open scoped ContDiff

/-- **Smooth inverse function theorem on an open set, in Banach spaces.** Let `f` be `C^∞` on an open
subset `U` of a real Banach space `X`, with values in a real normed space `Y`, and suppose that the
derivative of `f` at `x ∈ U` is a continuous linear equivalence. Then `f` restricts to an open partial
homeomorphism `e` whose source contains `x` and lies in `U`, whose inverse is `C^∞` on its target, and
such that the derivative of `f` is a continuous linear equivalence at every point of the source. -/
theorem exists_openPartialHomeomorph_of_contDiffOn {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    {U : Set X} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : X} (hx : x ∈ U) (e' : X ≃L[ℝ] Y)
    (he : HasFDerivAt f (e' : X →L[ℝ] Y) x) :
    ∃ e : OpenPartialHomeomorph X Y, ⇑e = f ∧ x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, ∃ L : X ≃L[ℝ] Y, HasFDerivAt f (L : X →L[ℝ] Y) y := by
  first
  | exact _root_.solution hU hf hx e' he
  | (apply _root_.solution <;> assumption)

end SmoothInverse
