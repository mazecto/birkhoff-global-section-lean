import Mathlib
import Definitions.Def_HryniewiczCriterion_Basic
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_of_gaussLinkingIntegral_eq
import Theorems.Thm_exists_contDiffAt_leftInverse_of_injective_fderiv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Peel

section




section
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
/-- The explicit `4 × 4` determinant with rows `x, y, z, w`. -/
private def gl_det4 (x y z w : R4) : ℝ :=
  x 0 * y 1 * z 2 * w 3 - x 0 * y 1 * z 3 * w 2 - x 0 * y 2 * z 1 * w 3 + x 0 * y 2 * z 3 * w 1 + x 0 * y 3 * z 1 * w 2 - x 0 * y 3 * z 2 * w 1 - x 1 * y 0 * z 2 * w 3 + x 1 * y 0 * z 3 * w 2 + x 1 * y 2 * z 0 * w 3 - x 1 * y 2 * z 3 * w 0 - x 1 * y 3 * z 0 * w 2 + x 1 * y 3 * z 2 * w 0 + x 2 * y 0 * z 1 * w 3 - x 2 * y 0 * z 3 * w 1 - x 2 * y 1 * z 0 * w 3 + x 2 * y 1 * z 3 * w 0 + x 2 * y 3 * z 0 * w 1 - x 2 * y 3 * z 1 * w 0 - x 3 * y 0 * z 1 * w 2 + x 3 * y 0 * z 2 * w 1 + x 3 * y 1 * z 0 * w 2 - x 3 * y 1 * z 2 * w 0 - x 3 * y 2 * z 0 * w 1 + x 3 * y 2 * z 1 * w 0

private lemma gl_det_eq_det4 (x y z w : R4) : Matrix.det (Matrix.of ![x, y, z, w]) = gl_det4 x y z w := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, gl_det4, Fin.succAbove]
  ring

private lemma gl_volumeIn_eq (N a b c : R4) : volumeIn N a b c = -gl_det4 N a b c := by
  rw [volumeIn, gl_det_eq_det4]; simp only [gl_det4, Pi.neg_apply]; ring

private lemma gl_volumeIn_swap13 (N a b c : R4) : volumeIn N c b a = -volumeIn N a b c := by
  simp only [gl_volumeIn_eq, gl_det4]; ring

private lemma gl_volumeIn_swap23 (N a b c : R4) : volumeIn N a c b = -volumeIn N a b c := by
  simp only [gl_volumeIn_eq, gl_det4]; ring

private lemma gl_volumeIn_neg2 (N a b c : R4) : volumeIn N a (-b) c = -volumeIn N a b c := by
  simp only [gl_volumeIn_eq, gl_det4, Pi.neg_apply]; ring

private lemma gl_volumeIn_neg3 (N a b c : R4) : volumeIn N a b (-c) = -volumeIn N a b c := by
  simp only [gl_volumeIn_eq, gl_det4, Pi.neg_apply]; ring

private lemma gl_volumeIn_zero1 (N b c : R4) : volumeIn N 0 b c = 0 := by
  simp only [gl_volumeIn_eq, gl_det4, Pi.zero_apply]; ring

private lemma gl_volumeIn_zero2 (N a c : R4) : volumeIn N a 0 c = 0 := by
  simp only [gl_volumeIn_eq, gl_det4, Pi.zero_apply]; ring

/-- Cramer identity for `u ⊥ N`. -/
private lemma gl_cramer (N a b c u : R4) (hu : dot4 u N = 0) :
    dot4 u a * volumeIn N u b c + dot4 u b * volumeIn N a u c + dot4 u c * volumeIn N a b u =
      dot4 u u * volumeIn N a b c := by
  have hu' : gl_det4 u a b c * dot4 u N = 0 := by rw [hu, mul_zero]
  simp only [gl_volumeIn_eq, gl_det4, dot4, Fin.sum_univ_four, Pi.neg_apply] at hu' ⊢
  linear_combination hu'

/-- Derivative of `x ↦ V(a x, b x, c x)`. -/
private lemma gl_hasDerivAt_volumeIn (N : R4) {a b c : ℝ → R4} {a' b' c' : R4} {x : ℝ}
    (ha' : HasDerivAt a a' x) (hb' : HasDerivAt b b' x) (hc' : HasDerivAt c c' x) :
    HasDerivAt (fun x => volumeIn N (a x) (b x) (c x))
      (volumeIn N a' (b x) (c x) + volumeIn N (a x) b' (c x) + volumeIn N (a x) (b x) c') x := by
  have ha : ∀ i, HasDerivAt (fun x => a x i) (a' i) x := fun i => (hasDerivAt_pi.1 ha') i
  have hb : ∀ i, HasDerivAt (fun x => b x i) (b' i) x := fun i => (hasDerivAt_pi.1 hb') i
  have hc : ∀ i, HasDerivAt (fun x => c x i) (c' i) x := fun i => (hasDerivAt_pi.1 hc') i
  have h := (((((((((((((((((((((((((((ha 1).mul (hb 2)).mul (hc 3)).const_mul (N 0)).sub ((((ha 1).mul (hb 3)).mul (hc 2)).const_mul (N 0))).sub ((((ha 2).mul (hb 1)).mul (hc 3)).const_mul (N 0))).add ((((ha 2).mul (hb 3)).mul (hc 1)).const_mul (N 0))).add ((((ha 3).mul (hb 1)).mul (hc 2)).const_mul (N 0))).sub ((((ha 3).mul (hb 2)).mul (hc 1)).const_mul (N 0))).sub ((((ha 0).mul (hb 2)).mul (hc 3)).const_mul (N 1))).add ((((ha 0).mul (hb 3)).mul (hc 2)).const_mul (N 1))).add ((((ha 2).mul (hb 0)).mul (hc 3)).const_mul (N 1))).sub ((((ha 2).mul (hb 3)).mul (hc 0)).const_mul (N 1))).sub ((((ha 3).mul (hb 0)).mul (hc 2)).const_mul (N 1))).add ((((ha 3).mul (hb 2)).mul (hc 0)).const_mul (N 1))).add ((((ha 0).mul (hb 1)).mul (hc 3)).const_mul (N 2))).sub ((((ha 0).mul (hb 3)).mul (hc 1)).const_mul (N 2))).sub ((((ha 1).mul (hb 0)).mul (hc 3)).const_mul (N 2))).add ((((ha 1).mul (hb 3)).mul (hc 0)).const_mul (N 2))).add ((((ha 3).mul (hb 0)).mul (hc 1)).const_mul (N 2))).sub ((((ha 3).mul (hb 1)).mul (hc 0)).const_mul (N 2))).sub ((((ha 0).mul (hb 1)).mul (hc 2)).const_mul (N 3))).add ((((ha 0).mul (hb 2)).mul (hc 1)).const_mul (N 3))).add ((((ha 1).mul (hb 0)).mul (hc 2)).const_mul (N 3))).sub ((((ha 1).mul (hb 2)).mul (hc 0)).const_mul (N 3))).sub ((((ha 2).mul (hb 0)).mul (hc 1)).const_mul (N 3))).add ((((ha 2).mul (hb 1)).mul (hc 0)).const_mul (N 3))).neg
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq h
    (Filter.Eventually.of_forall fun y => ?_)) ?_
  · simp only [gl_volumeIn_eq, gl_det4, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]; ring
  · simp only [gl_volumeIn_eq, gl_det4, Pi.mul_apply]; ring

private lemma gl_dot4_self_nonneg (u : R4) : 0 ≤ dot4 u u := by
  simp only [dot4, Fin.sum_univ_four]
  nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2),
    mul_self_nonneg (u 3)]

private lemma gl_euclidNorm_sq (u : R4) : euclidNorm u ^ 2 = dot4 u u :=
  Real.sq_sqrt (gl_dot4_self_nonneg u)

private lemma gl_dot4_self_pos {u : R4} (hu : u ≠ 0) : 0 < dot4 u u := by
  rcases (gl_dot4_self_nonneg u).lt_or_eq with h | h
  · exact h
  · exfalso; apply hu
    have h0 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by
      have := h.symm; simp only [dot4, Fin.sum_univ_four] at this; nlinarith
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2),
      sq_nonneg (u 3)]

private lemma gl_euclidNorm_pos {u : R4} (hu : u ≠ 0) : 0 < euclidNorm u :=
  Real.sqrt_pos.2 (gl_dot4_self_pos hu)

private lemma gl_hasDerivAt_dot4 {a b : ℝ → R4} {a' b' : R4} {x : ℝ} (ha' : HasDerivAt a a' x)
    (hb' : HasDerivAt b b' x) :
    HasDerivAt (fun x => dot4 (a x) (b x)) (dot4 a' (b x) + dot4 (a x) b') x := by
  have ha : ∀ i, HasDerivAt (fun x => a x i) (a' i) x := fun i => (hasDerivAt_pi.1 ha') i
  have hb : ∀ i, HasDerivAt (fun x => b x i) (b' i) x := fun i => (hasDerivAt_pi.1 hb') i
  have h := ((((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2))).add
    ((ha 3).mul (hb 3))
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq h
    (Filter.Eventually.of_forall fun y => ?_)) ?_
  · simp only [dot4, Fin.sum_univ_four, Pi.add_apply, Pi.mul_apply]
  · simp only [dot4, Fin.sum_univ_four]; ring

private lemma gl_hasDerivAt_euclidNorm {u : ℝ → R4} {u' : R4} {x : ℝ} (hu' : HasDerivAt u u' x)
    (hne : u x ≠ 0) :
    HasDerivAt (fun x => euclidNorm (u x)) (dot4 (u x) u' / euclidNorm (u x)) x := by
  have hq := gl_hasDerivAt_dot4 hu' hu'
  have h := hq.sqrt (gl_dot4_self_pos hne).ne'
  have hs : dot4 u' (u x) = dot4 (u x) u' := by
    simp only [dot4, Fin.sum_univ_four]; ring
  refine HasDerivAt.congr_deriv (f := fun x => euclidNorm (u x)) h ?_
  rw [hs]; simp only [euclidNorm]; field_simp; ring

/-- The Gauss integrand `V(a, b, u) / |u|³`. -/
private def gl_integrand (N a b u : R4) : ℝ := volumeIn N a b u / euclidNorm u ^ 3

/-- Its derivative along `(a', b', u')`. -/
private def gl_integrandDeriv (N a b u a' b' u' : R4) : ℝ :=
  (volumeIn N a' b u + volumeIn N a b' u + volumeIn N a b u') / euclidNorm u ^ 3 -
    3 * volumeIn N a b u * dot4 u u' / euclidNorm u ^ 5

private lemma gl_hasDerivAt_integrand (N : R4) {a b u : ℝ → R4} {a' b' u' : R4} {x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (hu : HasDerivAt u u' x) (hne : u x ≠ 0) :
    HasDerivAt (fun x => gl_integrand N (a x) (b x) (u x))
      (gl_integrandDeriv N (a x) (b x) (u x) a' b' u') x := by
  have hV := gl_hasDerivAt_volumeIn N ha hb hu
  have hr := (gl_hasDerivAt_euclidNorm hu hne).pow 3
  have hpos := gl_euclidNorm_pos hne
  have h := hV.div hr (pow_pos hpos 3).ne'
  have e : (fun x => gl_integrand N (a x) (b x) (u x)) =
      fun x => volumeIn N (a x) (b x) (u x) / euclidNorm (u x) ^ 3 := rfl
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  simp only [gl_integrandDeriv, Pi.pow_apply]
  field_simp
  ring

/-- The closedness identity of the Gauss 2-form at a point (`u ⊥ N`, `u ≠ 0`):
`∂_τ f = ∂_s P - ∂_t Q` with `f = G(A_s, B_t, u)`, `P = G(u_τ, B_t, u)`, `Q = G(A_s, u_τ, u)`,
once the mixed partials `X = A_{sτ} = A_{τs}`, `Y = B_{tτ} = B_{τt}` are identified. -/
private lemma gl_closed_identity (N a b c u X Y : R4) (hu : dot4 u N = 0) (hne : u ≠ 0) :
    gl_integrandDeriv N a b u X Y c =
      gl_integrandDeriv N c b u X 0 a - gl_integrandDeriv N a c u 0 (-Y) (-b) := by
  have hpos := gl_euclidNorm_pos hne
  have hsq := gl_euclidNorm_sq u
  have key := gl_cramer N a b c u hu
  have hneg : dot4 u (-b) = -dot4 u b := by
    simp only [dot4, Fin.sum_univ_four, Pi.neg_apply]; ring
  simp only [gl_integrandDeriv, gl_volumeIn_zero1, gl_volumeIn_zero2, gl_volumeIn_neg2,
    gl_volumeIn_neg3, hneg]
  rw [gl_volumeIn_swap13 N a b c, gl_volumeIn_swap23 N a b c, gl_volumeIn_swap13 N u b c,
    gl_volumeIn_swap23 N a u c]
  rw [← hsq] at key
  set r := euclidNorm u
  have hs : r * r⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  simp only [div_eq_mul_inv, ← inv_pow]
  set s := r⁻¹
  linear_combination (-3 * s ^ 5) * key + (-3 * volumeIn N a b c * s ^ 3 * (1 + r * s)) * hs

end HryniewiczCriterion
end

section
 open MeasureTheory Set
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
section Partials
variable {A : ℝ → ℝ → R4} (hA : ContDiff ℝ 2 (Function.uncurry A))
include hA
private lemma gl_contDiff_fderiv : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry A)) :=
  hA.fderiv_right (m := 1) (by norm_num)

private lemma gl_hasDerivAt_fst (τ s : ℝ) :
    HasDerivAt (fun τ => A τ s) (fderiv ℝ (Function.uncurry A) (τ, s) (1, 0)) τ := by
  have hd : HasFDerivAt (Function.uncurry A) (fderiv ℝ (Function.uncurry A) (τ, s)) (τ, s) :=
    ((hA.differentiable (by simp)) (τ, s)).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (l := Function.uncurry A) (f := fun τ => ((τ, s) : ℝ × ℝ)) τ hd
    ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ s))

private lemma gl_hasDerivAt_snd (τ s : ℝ) :
    HasDerivAt (A τ) (fderiv ℝ (Function.uncurry A) (τ, s) (0, 1)) s := by
  have hd : HasFDerivAt (Function.uncurry A) (fderiv ℝ (Function.uncurry A) (τ, s)) (τ, s) :=
    ((hA.differentiable (by simp)) (τ, s)).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (l := Function.uncurry A) (f := fun s => ((τ, s) : ℝ × ℝ)) s hd
    ((hasDerivAt_const s τ).prodMk (hasDerivAt_id s))

private lemma gl_hasDerivAt_fderiv_fst (τ s : ℝ) (v : ℝ × ℝ) :
    HasDerivAt (fun τ => fderiv ℝ (Function.uncurry A) (τ, s) v)
      (fderiv ℝ (fderiv ℝ (Function.uncurry A)) (τ, s) (1, 0) v) τ := by
  have hD := gl_contDiff_fderiv hA
  have hd : HasFDerivAt (fderiv ℝ (Function.uncurry A))
      (fderiv ℝ (fderiv ℝ (Function.uncurry A)) (τ, s)) (τ, s) :=
    ((hD.differentiable (by simp)) (τ, s)).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ R4 v).hasFDerivAt.comp_hasDerivAt τ
    (HasFDerivAt.comp_hasDerivAt (f := fun τ => ((τ, s) : ℝ × ℝ)) τ hd
      ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ s)))

private lemma gl_hasDerivAt_fderiv_snd (τ s : ℝ) (v : ℝ × ℝ) :
    HasDerivAt (fun s => fderiv ℝ (Function.uncurry A) (τ, s) v)
      (fderiv ℝ (fderiv ℝ (Function.uncurry A)) (τ, s) (0, 1) v) s := by
  have hD := gl_contDiff_fderiv hA
  have hd : HasFDerivAt (fderiv ℝ (Function.uncurry A))
      (fderiv ℝ (fderiv ℝ (Function.uncurry A)) (τ, s)) (τ, s) :=
    ((hD.differentiable (by simp)) (τ, s)).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ R4 v).hasFDerivAt.comp_hasDerivAt s
    (HasFDerivAt.comp_hasDerivAt (f := fun s => ((τ, s) : ℝ × ℝ)) s hd
      ((hasDerivAt_const s τ).prodMk (hasDerivAt_id s)))

private lemma gl_fderiv_symm (p v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (Function.uncurry A)) p v w =
      fderiv ℝ (fderiv ℝ (Function.uncurry A)) p w v :=
  hA.contDiffAt.isSymmSndFDerivAt (by simp) v w

private lemma gl_continuous_fderiv_apply (v : ℝ × ℝ) :
    Continuous fun p => fderiv ℝ (Function.uncurry A) p v :=
  (gl_contDiff_fderiv hA).continuous.clm_apply continuous_const

private lemma gl_continuous_fderiv2_apply (v w : ℝ × ℝ) :
    Continuous fun p => fderiv ℝ (fderiv ℝ (Function.uncurry A)) p v w :=
  (((gl_contDiff_fderiv hA).continuous_fderiv (by norm_num)).clm_apply
    continuous_const).clm_apply continuous_const

end Partials
private lemma gl_continuous_volumeIn {X : Type*} [TopologicalSpace X] (N : R4) {a b c : X → R4}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun p => volumeIn N (a p) (b p) (c p) := by
  have ha' := fun i => (continuous_apply i).comp ha
  have hb' := fun i => (continuous_apply i).comp hb
  have hc' := fun i => (continuous_apply i).comp hc
  simp only [gl_volumeIn_eq, gl_det4]
  simp only [Function.comp_def] at ha' hb' hc'
  fun_prop

private lemma gl_continuous_euclidNorm {X : Type*} [TopologicalSpace X] {u : X → R4} (hu : Continuous u) :
    Continuous fun p => euclidNorm (u p) := by
  have hu' := fun i => (continuous_apply i).comp hu
  simp only [Function.comp_def] at hu'
  simp only [euclidNorm, dot4, Fin.sum_univ_four]
  fun_prop

private lemma gl_continuous_dot4 {X : Type*} [TopologicalSpace X] {u v : X → R4} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun p => dot4 (u p) (v p) := by
  have hu' := fun i => (continuous_apply i).comp hu
  have hv' := fun i => (continuous_apply i).comp hv
  simp only [Function.comp_def] at hu' hv'
  simp only [dot4, Fin.sum_univ_four]
  fun_prop

private lemma gl_continuous_integrand {X : Type*} [TopologicalSpace X] (N : R4) {a b u : X → R4}
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) (hne : ∀ p, u p ≠ 0) :
    Continuous fun p => gl_integrand N (a p) (b p) (u p) :=
  (gl_continuous_volumeIn N ha hb hu).div ((gl_continuous_euclidNorm hu).pow 3)
    fun p => pow_ne_zero 3 (gl_euclidNorm_pos (hne p)).ne'

private lemma gl_continuous_integrandDeriv {X : Type*} [TopologicalSpace X] (N : R4)
    {a b u a' b' u' : X → R4} (ha : Continuous a) (hb : Continuous b) (hu : Continuous u)
    (ha' : Continuous a') (hb' : Continuous b') (hu' : Continuous u') (hne : ∀ p, u p ≠ 0) :
    Continuous fun p => gl_integrandDeriv N (a p) (b p) (u p) (a' p) (b' p) (u' p) := by
  have hr := gl_continuous_euclidNorm hu
  have hr0 : ∀ p, euclidNorm (u p) ≠ 0 := fun p => (gl_euclidNorm_pos (hne p)).ne'
  refine Continuous.sub ?_ ?_
  · exact ((((gl_continuous_volumeIn N ha' hb hu).add (gl_continuous_volumeIn N ha hb' hu)).add
      (gl_continuous_volumeIn N ha hb hu'))).div (hr.pow 3) fun p => pow_ne_zero 3 (hr0 p)
  · exact (((continuous_const.mul (gl_continuous_volumeIn N ha hb hu)).mul
      (gl_continuous_dot4 hu hu'))).div (hr.pow 5) fun p => pow_ne_zero 5 (hr0 p)



/-- Fubini on `[0,1]²` for a continuous integrand. -/
private lemma gl_integral_integral_swap_unit {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f x y := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma gl_continuous_param {X : Type*} [TopologicalSpace X] {F : X → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) : Continuous fun x => ∫ t in (0 : ℝ)..1, F x t :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1

private lemma gl_triple_swap {G : ℝ → ℝ → ℝ → ℝ}
    (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, G τ s t =
      ∫ τ in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G τ s t := by
  have h1 : ∀ s, ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, G τ s t =
      ∫ τ in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G τ s t := fun s =>
    gl_integral_integral_swap_unit (f := fun t τ => G τ s t)
      (hG.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, s, q.1)))
  simp only [h1]
  refine gl_integral_integral_swap_unit (f := fun s τ => ∫ t in (0 : ℝ)..1, G τ s t) ?_
  exact gl_continuous_param (F := fun (q : ℝ × ℝ) t => G q.2 q.1 t)
    (hG.comp (by fun_prop : Continuous fun r : (ℝ × ℝ) × ℝ => (r.1.2, r.1.1, r.2)))

/-- The integral bookkeeping behind the homotopy invariance. -/
private lemma gl_homotopy_assemble {f F' Ps Qt : ℝ → ℝ → ℝ → ℝ}
    (cf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (cF' : Continuous fun p : ℝ × ℝ × ℝ => F' p.1 p.2.1 p.2.2)
    (cPs : Continuous fun p : ℝ × ℝ × ℝ => Ps p.1 p.2.1 p.2.2)
    (cQt : Continuous fun p : ℝ × ℝ × ℝ => Qt p.1 p.2.1 p.2.2)
    (S1 : ∀ s t, f 1 s t - f 0 s t = ∫ τ in (0 : ℝ)..1, F' τ s t)
    (hclosed : ∀ τ s t, F' τ s t = Ps τ s t - Qt τ s t)
    (S2 : ∀ τ t, ∫ s in (0 : ℝ)..1, Ps τ s t = 0)
    (S3 : ∀ τ s, ∫ t in (0 : ℝ)..1, Qt τ s t = 0) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f 0 s t =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f 1 s t := by
  have int3 : ∀ {G : ℝ → ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) →
      ∀ τ, Continuous fun s => ∫ t in (0 : ℝ)..1, G τ s t := by
    intro G hG τ
    exact gl_continuous_param (F := fun s t => G τ s t)
      (hG.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (τ, q.1, q.2)))
  have int3' : ∀ {G : ℝ → ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) →
      ∀ τ s, Continuous fun t => G τ s t := by
    intro G hG τ s
    exact hG.comp (by fun_prop : Continuous fun t : ℝ => (τ, s, t))
  have step : ∀ τ, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F' τ s t = 0 := by
    intro τ
    have e : ∀ s, ∫ t in (0 : ℝ)..1, F' τ s t =
        (∫ t in (0 : ℝ)..1, Ps τ s t) - ∫ t in (0 : ℝ)..1, Qt τ s t := by
      intro s
      simp only [hclosed]
      exact intervalIntegral.integral_sub ((int3' cPs τ s).intervalIntegrable 0 1)
        ((int3' cQt τ s).intervalIntegrable 0 1)
    simp only [e, S3, sub_zero]
    rw [gl_integral_integral_swap_unit (f := fun s t => Ps τ s t)
      (cPs.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (τ, q.1, q.2)))]
    simp only [S2, intervalIntegral.integral_zero]
  have total : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f 1 s t) -
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f 0 s t = 0 := by
    have e : ∀ s, (∫ t in (0 : ℝ)..1, f 1 s t) - ∫ t in (0 : ℝ)..1, f 0 s t =
        ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F' τ s t := by
      intro s
      rw [← intervalIntegral.integral_sub ((int3' cf 1 s).intervalIntegrable 0 1)
        ((int3' cf 0 s).intervalIntegrable 0 1)]
      simp only [S1]
    rw [← intervalIntegral.integral_sub ((int3 cf 1).intervalIntegrable 0 1)
      ((int3 cf 0).intervalIntegrable 0 1)]
    simp only [e]
    rw [gl_triple_swap (G := F') cF']
    simp only [step, intervalIntegral.integral_zero]
  exact (sub_eq_zero.1 total).symm



private theorem gl_gauss_homotopy (N : R4) (A B : ℝ → ℝ → R4)
    (hA : ContDiff ℝ 2 (Function.uncurry A)) (hB : ContDiff ℝ 2 (Function.uncurry B))
    (hAper : ∀ τ s, A τ (s + 1) = A τ s) (hBper : ∀ τ t, B τ (t + 1) = B τ t)
    (hN : ∀ τ s t, dot4 (A τ s - B τ t) N = 0) (hne : ∀ τ s t, A τ s ≠ B τ t) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        gl_integrand N (deriv (A 0) s) (deriv (B 0) t) (A 0 s - B 0 t) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        gl_integrand N (deriv (A 1) s) (deriv (B 1) t) (A 1 s - B 1 t) := by
  set DA := fderiv ℝ (Function.uncurry A)
  set DB := fderiv ℝ (Function.uncurry B)
  set D2A := fderiv ℝ DA
  set D2B := fderiv ℝ DB
  set e1 : ℝ × ℝ := (1, 0)
  set e2 : ℝ × ℝ := (0, 1)
  -- the pieces, as functions of `(τ, s, t)`
  set As : ℝ → ℝ → R4 := fun τ s => DA (τ, s) e2
  set Bt : ℝ → ℝ → R4 := fun τ t => DB (τ, t) e2
  set c : ℝ → ℝ → ℝ → R4 := fun τ s t => DA (τ, s) e1 - DB (τ, t) e1
  set u : ℝ → ℝ → ℝ → R4 := fun τ s t => A τ s - B τ t
  set X : ℝ → ℝ → R4 := fun τ s => D2A (τ, s) e1 e2
  set Y : ℝ → ℝ → R4 := fun τ t => D2B (τ, t) e1 e2
  set f : ℝ → ℝ → ℝ → ℝ := fun τ s t => gl_integrand N (As τ s) (Bt τ t) (u τ s t)
  set F' : ℝ → ℝ → ℝ → ℝ := fun τ s t =>
    gl_integrandDeriv N (As τ s) (Bt τ t) (u τ s t) (X τ s) (Y τ t) (c τ s t)
  set Ps : ℝ → ℝ → ℝ → ℝ := fun τ s t =>
    gl_integrandDeriv N (c τ s t) (Bt τ t) (u τ s t) (X τ s) 0 (As τ s)
  set Qt : ℝ → ℝ → ℝ → ℝ := fun τ s t =>
    gl_integrandDeriv N (As τ s) (c τ s t) (u τ s t) 0 (-Y τ t) (-Bt τ t)
  have hu0 : ∀ τ s t, u τ s t ≠ 0 := fun τ s t => sub_ne_zero.2 (hne τ s t)
  have hderA : ∀ τ s, deriv (A τ) s = As τ s := fun τ s => (gl_hasDerivAt_snd hA τ s).deriv
  have hderB : ∀ τ t, deriv (B τ) t = Bt τ t := fun τ t => (gl_hasDerivAt_snd hB τ t).deriv
  -- continuity on `ℝ × ℝ × ℝ`
  have cA : Continuous fun p : ℝ × ℝ × ℝ => A p.1 p.2.1 :=
    hA.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ))
  have cB : Continuous fun p : ℝ × ℝ × ℝ => B p.1 p.2.2 :=
    hB.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ))
  have cDA : ∀ v, Continuous fun p : ℝ × ℝ × ℝ => DA (p.1, p.2.1) v := fun v =>
    (gl_continuous_fderiv_apply hA v).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ))
  have cDB : ∀ v, Continuous fun p : ℝ × ℝ × ℝ => DB (p.1, p.2.2) v := fun v =>
    (gl_continuous_fderiv_apply hB v).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ))
  have cX : Continuous fun p : ℝ × ℝ × ℝ => X p.1 p.2.1 :=
    (gl_continuous_fderiv2_apply hA e1 e2).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ))
  have cY : Continuous fun p : ℝ × ℝ × ℝ => Y p.1 p.2.2 :=
    (gl_continuous_fderiv2_apply hB e1 e2).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ))
  have cu : Continuous fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2 := cA.sub cB
  have cc : Continuous fun p : ℝ × ℝ × ℝ => c p.1 p.2.1 p.2.2 := (cDA e1).sub (cDB e1)
  have hu0' : ∀ p : ℝ × ℝ × ℝ, u p.1 p.2.1 p.2.2 ≠ 0 := fun p => hu0 _ _ _
  have cF' : Continuous fun p : ℝ × ℝ × ℝ => F' p.1 p.2.1 p.2.2 :=
    gl_continuous_integrandDeriv N (cDA e2) (cDB e2) cu cX cY cc hu0'
  have cPs : Continuous fun p : ℝ × ℝ × ℝ => Ps p.1 p.2.1 p.2.2 :=
    gl_continuous_integrandDeriv N cc (cDB e2) cu cX continuous_const (cDA e2) hu0'
  have cQt : Continuous fun p : ℝ × ℝ × ℝ => Qt p.1 p.2.1 p.2.2 :=
    gl_continuous_integrandDeriv N (cDA e2) cc cu continuous_const cY.neg (cDB e2).neg hu0'
  have cf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2 :=
    gl_continuous_integrand N (cDA e2) (cDB e2) cu hu0'
  -- pointwise closedness
  have hclosed : ∀ τ s t, F' τ s t = Ps τ s t - Qt τ s t := fun τ s t =>
    gl_closed_identity N (As τ s) (Bt τ t) (c τ s t) (u τ s t) (X τ s) (Y τ t) (hN τ s t)
      (hu0 τ s t)
  -- S1: FTC in `τ`
  have S1 : ∀ s t, f 1 s t - f 0 s t = ∫ τ in (0 : ℝ)..1, F' τ s t := by
    intro s t
    have hder : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ => f τ s t) (F' τ s t) τ := by
      intro τ _
      have hu : HasDerivAt (fun τ => u τ s t) (c τ s t) τ :=
        (gl_hasDerivAt_fst hA τ s).sub (gl_hasDerivAt_fst hB τ t)
      exact gl_hasDerivAt_integrand N (gl_hasDerivAt_fderiv_fst hA τ s e2)
        (gl_hasDerivAt_fderiv_fst hB τ t e2) hu (hu0 τ s t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((cF'.comp (by fun_prop : Continuous fun τ : ℝ => (τ, s, t))).intervalIntegrable 0 1)]
  -- S2: FTC in `s`, periodicity
  have S2 : ∀ τ t, ∫ s in (0 : ℝ)..1, Ps τ s t = 0 := by
    intro τ t
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s => gl_integrand N (c τ s t) (Bt τ t) (u τ s t)) (Ps τ s t) s := by
      intro s _
      have hc : HasDerivAt (fun s => c τ s t) (X τ s) s := by
        have h := (gl_hasDerivAt_fderiv_snd hA τ s e1).sub_const (DB (τ, t) e1)
        rwa [gl_fderiv_symm hA (τ, s) e2 e1] at h
      have hu : HasDerivAt (fun s => u τ s t) (As τ s) s :=
        (gl_hasDerivAt_snd hA τ s).sub_const (B τ t)
      exact gl_hasDerivAt_integrand N hc (hasDerivAt_const s (Bt τ t)) hu (hu0 τ s t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((cPs.comp (by fun_prop : Continuous fun s : ℝ => (τ, s, t))).intervalIntegrable 0 1)]
    have h1 : A τ 1 = A τ 0 := by simpa using hAper τ 0
    have h2 : DA (τ, 1) e1 = DA (τ, 0) e1 := by
      have h := gl_hasDerivAt_fst hA τ 1
      have hfun : (fun τ => A τ 1) = fun τ => A τ 0 := funext fun τ => by simpa using hAper τ 0
      rw [hfun] at h
      exact h.unique (gl_hasDerivAt_fst hA τ 0)
    simp only [c, u, h1, h2, sub_self]
  -- S3: FTC in `t`, periodicity
  have S3 : ∀ τ s, ∫ t in (0 : ℝ)..1, Qt τ s t = 0 := by
    intro τ s
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun t => gl_integrand N (As τ s) (c τ s t) (u τ s t)) (Qt τ s t) t := by
      intro t _
      have hc : HasDerivAt (fun t => c τ s t) (-Y τ t) t := by
        have h := (gl_hasDerivAt_fderiv_snd hB τ t e1).const_sub (DA (τ, s) e1)
        rwa [gl_fderiv_symm hB (τ, t) e2 e1] at h
      have hu : HasDerivAt (fun t => u τ s t) (-Bt τ t) t :=
        (gl_hasDerivAt_snd hB τ t).const_sub (A τ s)
      exact gl_hasDerivAt_integrand N (hasDerivAt_const t (As τ s)) hc hu (hu0 τ s t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((cQt.comp (by fun_prop : Continuous fun t : ℝ => (τ, s, t))).intervalIntegrable 0 1)]
    have h1 : B τ 1 = B τ 0 := by simpa using hBper τ 0
    have h2 : DB (τ, 1) e1 = DB (τ, 0) e1 := by
      have h := gl_hasDerivAt_fst hB τ 1
      have hfun : (fun τ => B τ 1) = fun τ => B τ 0 := funext fun τ => by simpa using hBper τ 0
      rw [hfun] at h
      exact h.unique (gl_hasDerivAt_fst hB τ 0)
    simp only [c, u, h1, h2, sub_self]
  simp only [hderA, hderB]
  exact gl_homotopy_assemble cf cF' cPs cQt S1 hclosed S2 S3

end HryniewiczCriterion
end

section
 open MeasureTheory Set
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
/-- The raw Gauss double integral of two curves in `N^⊥` (without the factor `(4π)⁻¹`). -/
private def tw_G (N : R4) (A B : ℝ → R4) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, gl_integrand N (deriv A s) (deriv B t) (A s - B t)

end HryniewiczCriterion
end

section
 open MeasureTheory Set
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
private lemma gl_dot4_comm (x y : R4) : dot4 x y = dot4 y x := by
  simp only [dot4, Fin.sum_univ_four]; ring

private lemma gl_dot4_sub_left (x y v : R4) : dot4 (x - y) v = dot4 x v - dot4 y v := by
  simp only [dot4, Fin.sum_univ_four, Pi.sub_apply]; ring

private lemma gl_dot4_smul_left (c : ℝ) (x v : R4) : dot4 (c • x) v = c * dot4 x v := by
  simp only [dot4, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

private lemma gl_dot4_sub_right (v x y : R4) : dot4 v (x - y) = dot4 v x - dot4 v y := by
  simp only [dot4, Fin.sum_univ_four, Pi.sub_apply]; ring

private lemma gl_dot4_smul_right (c : ℝ) (v x : R4) : dot4 v (c • x) = c * dot4 v x := by
  simp only [dot4, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

private lemma gl_eq_of_dot4_sub {x y : R4} (h : dot4 (x - y) (x - y) = 0) : x = y := by
  by_contra hne
  exact (gl_dot4_self_pos (sub_ne_zero.2 hne)).ne' h

private lemma gl_dot4_self_of_unit {y : R4} (hy : euclidNorm y = 1) : dot4 y y = 1 := by
  rw [← gl_euclidNorm_sq, hy]; norm_num

/-- Unit vectors with inner product `1` coincide. -/
private lemma gl_eq_of_dot4_eq_one {y N : R4} (hy : dot4 y y = 1) (hN : dot4 N N = 1)
    (h : dot4 y N = 1) : y = N := by
  apply gl_eq_of_dot4_sub
  rw [gl_dot4_sub_left, gl_dot4_sub_right, gl_dot4_sub_right, gl_dot4_comm N y, hy, hN, h]
  ring



private lemma gl_contDiff_dot4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {x y : E → R4} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n fun p => dot4 (x p) (y p) := by
  have hx' := fun i => contDiff_pi.1 hx i
  have hy' := fun i => contDiff_pi.1 hy i
  simp only [dot4, Fin.sum_univ_four]
  exact ((((hx' 0).mul (hy' 0)).add ((hx' 1).mul (hy' 1))).add ((hx' 2).mul (hy' 2))).add
    ((hx' 3).mul (hy' 3))

private lemma gl_contDiff_stereo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (N : R4) {y : E → R4} (hy : ContDiff ℝ n y) (hne : ∀ p, 1 - dot4 (y p) N ≠ 0) :
    ContDiff ℝ n fun p => stereographicFrom N (y p) := by
  simp only [stereographicFrom]
  exact ((contDiff_const.sub (gl_contDiff_dot4 hy contDiff_const)).inv hne).smul
    (hy.sub ((gl_contDiff_dot4 hy contDiff_const).smul contDiff_const))

section Rot
variable {a N : R4} (ha : dot4 a a ≠ 0) (haN : dot4 (a + N) (a + N) ≠ 0)
include ha haN
end Rot
private lemma gl_stereo_dot_N {N : R4} (hN : dot4 N N = 1) (y : R4) :
    dot4 (stereographicFrom N y) N = 0 := by
  simp only [stereographicFrom, gl_dot4_smul_left, gl_dot4_sub_left, hN]; ring

private lemma gl_stereo_inv {N y : R4} (hN : dot4 N N = 1) (hy : dot4 y y = 1) (hk : dot4 y N ≠ 1) :
    y = (dot4 (stereographicFrom N y) (stereographicFrom N y) + 1)⁻¹ •
      ((2 : ℝ) • stereographicFrom N y +
        (dot4 (stereographicFrom N y) (stereographicFrom N y) - 1) • N) := by
  obtain ⟨k, hkeq⟩ : ∃ k, dot4 y N = k := ⟨_, rfl⟩
  rw [hkeq] at hk
  have h1k : 1 - k ≠ 0 := sub_ne_zero.2 (Ne.symm hk)
  have hst : stereographicFrom N y = (1 - k)⁻¹ • (y - k • N) := by
    rw [stereographicFrom, hkeq]
  have hpp : dot4 (stereographicFrom N y) (stereographicFrom N y) = (1 + k) / (1 - k) := by
    rw [hst]
    simp only [gl_dot4_smul_left, gl_dot4_smul_right, gl_dot4_sub_left,
      gl_dot4_sub_right, hy, hN, gl_dot4_comm N y, hkeq]
    field_simp
    ring
  rw [hpp, hst]
  have h2 : (1 + k) / (1 - k) + 1 = 2 / (1 - k) := by field_simp; ring
  rw [h2]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

private lemma gl_stereo_injective {N y₁ y₂ : R4} (hN : dot4 N N = 1) (hy₁ : dot4 y₁ y₁ = 1)
    (hy₂ : dot4 y₂ y₂ = 1) (hk₁ : dot4 y₁ N ≠ 1) (hk₂ : dot4 y₂ N ≠ 1)
    (h : stereographicFrom N y₁ = stereographicFrom N y₂) : y₁ = y₂ := by
  rw [gl_stereo_inv hN hy₁ hk₁, gl_stereo_inv hN hy₂ hk₂, h]



end HryniewiczCriterion
end

section
 open MeasureTheory Set
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
private lemma tw_gauss_eq_G (N : R4) (γ₁ γ₂ : ℝ → R4) :
    gaussLinkingIntegral N γ₁ γ₂ = (4 * Real.pi)⁻¹ *
      tw_G N (fun s => stereographicFrom N (γ₁ s)) (fun t => stereographicFrom N (γ₂ t)) := rfl

private lemma tw_one_sub_dot_ne {N y : R4} (hN : euclidNorm N = 1) (hy : euclidNorm y = 1) (hyN : y ≠ N) :
    1 - dot4 y N ≠ 0 := fun h0 =>
  hyN (gl_eq_of_dot4_eq_one (gl_dot4_self_of_unit hy) (gl_dot4_self_of_unit hN) (by linarith))

private lemma tw_stereo_ne {N y₁ y₂ : R4} (hN : euclidNorm N = 1) (hy₁ : euclidNorm y₁ = 1)
    (hy₂ : euclidNorm y₂ = 1) (h₁ : y₁ ≠ N) (h₂ : y₂ ≠ N) (hne : y₁ ≠ y₂) :
    stereographicFrom N y₁ ≠ stereographicFrom N y₂ := fun h =>
  hne (gl_stereo_injective (gl_dot4_self_of_unit hN) (gl_dot4_self_of_unit hy₁)
    (gl_dot4_self_of_unit hy₂) (fun e => (tw_one_sub_dot_ne hN hy₁ h₁) (by rw [e]; ring))
    (fun e => (tw_one_sub_dot_ne hN hy₂ h₂) (by rw [e]; ring)) h)

end HryniewiczCriterion
end

section
 open MeasureTheory Set
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
private lemma gl_hyperplane_null : volume {p : R4 | p 3 = 0} = 0 := by
  let S : Submodule ℝ R4 := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
  have hS : (S : Set R4) = {p : R4 | p 3 = 0} := by
    ext p; simp [S]
  rw [← hS]
  refine Measure.addHaar_submodule volume S ?_
  intro htop
  have h : (Pi.single 3 1 : R4) ∈ S := htop ▸ Submodule.mem_top
  simp [S] at h

private lemma gl_euclidNorm_smul (c : ℝ) (v : R4) : euclidNorm (c • v) = |c| * euclidNorm v := by
  have h : dot4 (c • v) (c • v) = c ^ 2 * dot4 v v := by
    rw [gl_dot4_smul_left, gl_dot4_smul_right]; ring
  rw [euclidNorm, euclidNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma gl_euclidNorm_normalize {v : R4} (hv : v ≠ 0) : euclidNorm (radialNormalize v) = 1 := by
  have hp := gl_euclidNorm_pos hv
  rw [radialNormalize, gl_euclidNorm_smul, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']

private lemma gl_eq_smul_of_normalize {v y : R4} (hv : v ≠ 0) (h : radialNormalize v = y) :
    v = euclidNorm v • y := by
  rw [← h, radialNormalize, smul_smul, mul_inv_cancel₀ (gl_euclidNorm_pos hv).ne', one_smul]



end HryniewiczCriterion
end

section
 open MeasureTheory Set
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
private lemma sf_contDiff_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E → R4} (hy : ContDiff ℝ 2 y) (hne : ∀ p, y p ≠ 0) :
    ContDiff ℝ 2 fun p => radialNormalize (y p) := by
  have hd : ContDiff ℝ 2 fun p => dot4 (y p) (y p) := gl_contDiff_dot4 hy hy
  have hs : ContDiff ℝ 2 fun p => euclidNorm (y p) :=
    hd.sqrt fun p => (gl_dot4_self_pos (hne p)).ne'
  exact (hs.inv fun p => (gl_euclidNorm_pos (hne p)).ne').smul hy

/-- The cone `{c • f v}` over a differentiable surface is null. -/
private lemma sf_cone_null (f : Plane → R4) (hf : Differentiable ℝ f) :
    volume {M : R4 | ∃ (c : ℝ) (v : Plane), M = c • f v} = 0 := by
  set F : R4 → R4 := fun p => p 2 • f ![p 0, p 1]
  have hsub : {M : R4 | ∃ (c : ℝ) (v : Plane), M = c • f v} ⊆ F '' {p : R4 | p 3 = 0} := by
    rintro M ⟨c, v, rfl⟩
    refine ⟨![v 0, v 1, c, 0], by simp, ?_⟩
    have hv : (![v 0, v 1] : Plane) = v := by ext i; fin_cases i <;> rfl
    simp [F, hv]
  have hF : DifferentiableOn ℝ F {p : R4 | p 3 = 0} := by
    intro p _
    have hl : Differentiable ℝ (fun p : R4 => (![p 0, p 1] : Plane)) := by
      rw [differentiable_pi]; intro i; fin_cases i <;> simp <;> fun_prop
    exact ((differentiableAt_apply 2 p).smul ((hf _).comp p (hl p))).differentiableWithinAt
  exact measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hF gl_hyperplane_null)

end HryniewiczCriterion
end

section
 open MeasureTheory Set Filter Topology
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
/-- The map `(τ, a, ε, μ) ↦ (τ, μ (Γ + ε E))`. -/
private def fpbL (Γ E : ℝ → ℝ → R4) (q : ℝ × ℝ × ℝ × ℝ) : ℝ × R4 :=
  (q.1, q.2.2.2 • (Γ q.1 q.2.1 + q.2.2.1 • E q.1 q.2.1))

private lemma fpbL_contDiff {Γ E : ℝ → ℝ → R4} (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ))
    (hE : ContDiff ℝ ∞ (Function.uncurry E)) : ContDiff ℝ ∞ (fpbL Γ E) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => Γ q.1 q.2.1) :=
    hΓ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => E q.1 q.2.1) :=
    hE.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) := by fun_prop
  have h4 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2) := by fun_prop
  exact contDiff_fst.prodMk (h4.smul (h1.add (h3.smul h2)))

private lemma fpbL_inj {Γ E : ℝ → ℝ → R4} (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ))
    (hE : ContDiff ℝ ∞ (Function.uncurry E)) (τ s : ℝ)
    (hli : LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s, E τ s]) :
    Function.Injective (fderiv ℝ (fpbL Γ E) (τ, s, 0, 1)) := by
  have hL := fpbL_contDiff hΓ hE
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨dτ, da, dε, dμ⟩ := v
  have hd : HasFDerivAt (fpbL Γ E) (fderiv ℝ (fpbL Γ E) (τ, s, 0, 1)) (τ, s, 0, 1) :=
    ((hL.differentiable (by simp)) _).hasFDerivAt
  have hτ : dτ = 0 := by
    have h1 := hd.fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ => (fpbL Γ E q).1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) (τ, s, 0, 1) := hasFDerivAt_fst
    have h3 := congrArg (fun T : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ => T (dτ, da, dε, dμ)) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, hv] at h3
    simpa using h3.symm
  subst hτ
  have hl : HasDerivAt (fun r : ℝ => ((τ, s, 0, 1) : ℝ × ℝ × ℝ × ℝ) + r • ((0 : ℝ), da, dε, dμ))
      ((0 : ℝ), da, dε, dμ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), da, dε, dμ)).const_add (τ, s, (0 : ℝ), (1 : ℝ))
  have h1' : HasDerivAt (fun r : ℝ => (fpbL Γ E ((τ, s, 0, 1) + r • ((0 : ℝ), da, dε, dμ))).2) 0 0 := by
    have h1 := hd.snd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have e : ((ContinuousLinearMap.snd ℝ ℝ R4).comp (fderiv ℝ (fpbL Γ E) (τ, s, 0, 1)))
        ((0 : ℝ), da, dε, dμ) = 0 := by rw [ContinuousLinearMap.comp_apply, hv]; rfl
    rw [e] at h1
    exact h1
  have hΓs : HasDerivAt (Γ τ) (deriv (Γ τ) s) s :=
    (((hΓ.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (Γ τ)).differentiable
      (by simp)) s).hasDerivAt
  have hEs : HasDerivAt (E τ) (deriv (E τ) s) s :=
    (((hE.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (E τ)).differentiable
      (by simp)) s).hasDerivAt
  have ha : HasDerivAt (fun r : ℝ => s + r * da) da 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const da).const_add s
  have hG : HasDerivAt (fun r : ℝ => Γ τ (s + r * da)) (da • deriv (Γ τ) s) 0 :=
    HasDerivAt.scomp_of_eq (0 : ℝ) hΓs ha (by simp)
  have hEE : HasDerivAt (fun r : ℝ => E τ (s + r * da)) (da • deriv (E τ) s) 0 :=
    HasDerivAt.scomp_of_eq (0 : ℝ) hEs ha (by simp)
  have he : HasDerivAt (fun r : ℝ => r * dε) dε 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const dε
  have hm : HasDerivAt (fun r : ℝ => 1 + r * dμ) dμ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dμ).const_add 1
  have h2 := hm.smul (hG.add (he.smul hEE))
  have h3 := h1'.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => by
    simp [fpbL]))
  have h4 : dμ • Γ τ s + da • deriv (Γ τ) s + dε • E τ s = 0 := by
    have := h3.symm
    simp at this
    rw [← this]; module
  have h5 := Fintype.linearIndependent_iff.1 hli ![dμ, da, dε] (by
    simpa [Fin.sum_univ_three] using h4)
  have e0 := h5 0
  have e1 := h5 1
  have e2 := h5 2
  simp at e0 e1 e2
  simp [e0, e1, e2]

private lemma fpb_sep {Γ E : ℝ → ℝ → R4} (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ))
    (hE : ContDiff ℝ ∞ (Function.uncurry E))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hEper : ∀ τ s, E τ (s + 1) = E τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s, E τ s]) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ,
      Γ τ t + ε • E τ t ≠ 0 ∧ ∀ μ : ℝ, 0 < μ → Γ τ s ≠ μ • (Γ τ t + ε • E τ t) := by
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, Γ τ s ≠ 0 := fun τ hτ s => by
    simpa using (hli τ hτ s).ne_zero 0
  have cΓ : Continuous fun p : ℝ × ℝ => Γ p.1 p.2 := hΓ.continuous
  have cE : Continuous fun p : ℝ × ℝ => E p.1 p.2 := hE.continuous
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set Pr : ℝ → ℝ × ℝ × ℝ → Prop := fun ε y => 0 < ε →
    Γ y.1 y.2.1 + ε • E y.1 y.2.1 ≠ 0 ∧
      ∀ μ : ℝ, 0 < μ → Γ y.1 (y.2.1 + y.2.2) ≠ μ • (Γ y.1 y.2.1 + ε • E y.1 y.2.1)
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ K, Pr ε y := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    obtain ⟨τ, t, d⟩ := y
    obtain ⟨hτ, ht, hd⟩ := hy
    simp only at hτ ht hd
    set W : ℝ × ℝ × ℝ × ℝ → R4 := fun z => Γ z.2.1 z.2.2.1 + z.1 • E z.2.1 z.2.2.1 with hW
    set V : ℝ × ℝ × ℝ × ℝ → R4 := fun z => Γ z.2.1 (z.2.2.1 + z.2.2.2) with hV
    have cW : Continuous W := by
      have h1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => Γ z.2.1 z.2.2.1 :=
        cΓ.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.2.2.1))
      have h2 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => E z.2.1 z.2.2.1 :=
        cE.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.2.2.1))
      exact h1.add (continuous_fst.smul h2)
    have cV : Continuous V :=
      cΓ.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.2.2.1 + z.2.2.2))
    set z₀ : ℝ × ℝ × ℝ × ℝ := (0, τ, t, d)
    have hW0 : W z₀ = Γ τ t := by simp [hW, z₀]
    have hV0 : V z₀ = Γ τ (t + d) := rfl
    have hWne : W z₀ ≠ 0 := by rw [hW0]; exact hne τ hτ t
    have hVne : V z₀ ≠ 0 := hne τ hτ _
    set M : ℝ × ℝ × ℝ × ℝ → ℝ := fun z => ‖V z‖ / ‖W z‖ with hM
    have cM : ContinuousAt M z₀ :=
      cV.norm.continuousAt.div cW.norm.continuousAt (norm_ne_zero_iff.2 hWne)
    have hM0 : 0 < M z₀ := div_pos (norm_pos_iff.2 hVne) (norm_pos_iff.2 hWne)
    have evW : ∀ᶠ z in 𝓝 z₀, W z ≠ 0 := cW.continuousAt.eventually_ne hWne
    have hμ : ∀ z, W z ≠ 0 → ∀ μ : ℝ, 0 < μ → V z = μ • W z → V z = M z • W z := by
      intro z hz μ hμ h
      have : M z = μ := by
        simp only [hM]
        rw [h, norm_smul, Real.norm_of_nonneg hμ.le, mul_div_assoc,
          div_self (norm_ne_zero_iff.2 hz), mul_one]
      rw [this]; exact h
    by_cases hcase : V z₀ = M z₀ • W z₀
    · obtain ⟨n, hn⟩ := hinj τ hτ (t + d) t (M z₀) hM0 (by rw [← hW0]; exact hcase)
      have hdn : d = n := by linarith
      have hn0 : n = 0 := by
        have h1 : ((n : ℤ) : ℝ) < 1 := by rw [← hdn]; linarith [hd.2]
        have h2 : (-1 : ℝ) < n := by rw [← hdn]; linarith [hd.1]
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      have hd0 : d = 0 := by rw [hdn, hn0]; simp
      have hM1 : M z₀ = 1 := by
        simp only [hM]
        rw [hW0, hV0, hd0, add_zero, div_self (norm_ne_zero_iff.2 (hne τ hτ t))]
      obtain ⟨g, -, hg⟩ := exists_contDiffAt_leftInverse_of_injective_fderiv
        (fpbL_contDiff hΓ hE).contDiffAt (fpbL_inj hΓ hE τ t (hli τ hτ t))
      have t1 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.2.2.1 + z.2.2.2, (0 : ℝ), (1 : ℝ)))
          (𝓝 z₀) (𝓝 (τ, t, 0, 1)) := by
        have : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.2.2.1 + z.2.2.2, (0 : ℝ), (1 : ℝ))) := by
          fun_prop
        simpa [z₀, hd0] using this.tendsto z₀
      have t2 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.2.2.1, z.1, M z))
          (𝓝 z₀) (𝓝 (τ, t, 0, 1)) := by
        have h1 : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.2.2.1, z.1, M z)) z₀ :=
          ContinuousAt.prodMk (by fun_prop) (ContinuousAt.prodMk (by fun_prop)
            (ContinuousAt.prodMk (by fun_prop) cM))
        have h2 := h1.tendsto
        simp only [hM1] at h2
        exact h2
      filter_upwards [evW, t1.eventually hg, t2.eventually hg] with z hz h1 h2 hε
      refine ⟨hz, fun μ hμ0 h => ?_⟩
      have h3 := hμ z hz μ hμ0 h
      have h4 : fpbL Γ E (z.2.1, z.2.2.1 + z.2.2.2, 0, 1) =
          fpbL Γ E (z.2.1, z.2.2.1, z.1, M z) := by
        simp only [fpbL, zero_smul, add_zero, one_smul]
        exact Prod.ext rfl h3
      rw [h4, h2] at h1
      have := congrArg (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) h1
      simp only at this
      exact hε.ne' this
    · have : ∀ᶠ z in 𝓝 z₀, V z - M z • W z ≠ 0 :=
        (cV.continuousAt.sub (cM.smul cW.continuousAt)).eventually_ne (sub_ne_zero.2 hcase)
      filter_upwards [evW, this] with z hz h1 hε
      exact ⟨hz, fun μ hμ0 h => h1 (sub_eq_zero.2 (hμ z hz μ hμ0 h))⟩
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨ε₀, hε₀, fun ε hε hεlt τ hτ s t => ?_⟩
  have pΓ : ∀ (n : ℤ) x, Γ τ (x + n) = Γ τ x := fun n x => by
    simpa using (show Function.Periodic (Γ τ) 1 from hΓper τ).int_mul n x
  have pE : ∀ (n : ℤ) x, E τ (x + n) = E τ x := fun n x => by
    simpa using (show Function.Periodic (E τ) 1 from hEper τ).int_mul n x
  set t' := Int.fract t
  have ht : t = t' + ⌊t⌋ := (Int.fract_add_floor t).symm
  set d := s - t' - round (s - t')
  have hd : |d| ≤ 1 / 2 := abs_sub_round _
  have hs : s = t' + d + (round (s - t') : ℤ) := by simp only [d]; ring
  have h := hball (y := ε) (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact hεlt) (τ, t', d)
    ⟨hτ, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, (abs_le.1 hd).1, (abs_le.1 hd).2⟩ hε
  rw [ht, pΓ, pE, hs, pΓ]
  exact h

end HryniewiczCriterion
end

section
 open MeasureTheory Set Filter Topology
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
/-- Push-offs of loops along a family of embedded loops and nowhere tangent fields. -/
private theorem isLinkingNumber_pushOff_of_isotopy_aux (Γ E : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hE : ContDiff ℝ ∞ (Function.uncurry E))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hEper : ∀ τ s, E τ (s + 1) = E τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s, E τ s]) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ n : ℤ,
      IsLinkingNumber (fun s => radialNormalize (Γ 0 s))
        (fun s => radialNormalize (Γ 0 s + ε • E 0 s)) n →
      IsLinkingNumber (fun s => radialNormalize (Γ 1 s))
        (fun s => radialNormalize (Γ 1 s + ε • E 1 s)) n := by
  obtain ⟨ε₀, hε₀, hsep⟩ := fpb_sep hΓ hE hΓper hEper hinj hli
  refine ⟨ε₀, hε₀, fun ε hε hlt n hn => ?_⟩
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ τ, σ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (σ p.1, p.2)) :=
    (hσc.comp contDiff_fst).prodMk contDiff_snd
  have cA' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Γ (σ p.1) p.2) := hΓ.comp hm
  have cE' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => E (σ p.1) p.2) := hE.comp hm
  have cB' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Γ (σ p.1) p.2 + ε • E (σ p.1) p.2) :=
    cA'.add (cE'.const_smul ε)
  have hA0 : ∀ p : ℝ × ℝ, Γ (σ p.1) p.2 ≠ 0 := fun p => by
    simpa using (hli _ (hσ p.1) p.2).ne_zero 0
  have hB0 : ∀ p : ℝ × ℝ, Γ (σ p.1) p.2 + ε • E (σ p.1) p.2 ≠ 0 := fun p =>
    (hsep ε hε hlt _ (hσ p.1) 0 p.2).1
  set R₁ : ℝ → ℝ → R4 := fun τ s => radialNormalize (Γ (σ τ) s)
  set R₂ : ℝ → ℝ → R4 := fun τ s => radialNormalize (Γ (σ τ) s + ε • E (σ τ) s)
  have hR₁ : ContDiff ℝ 2 (Function.uncurry R₁) :=
    sf_contDiff_normalize (cA'.of_le (by norm_cast)) hA0
  have hR₂ : ContDiff ℝ 2 (Function.uncurry R₂) :=
    sf_contDiff_normalize (cB'.of_le (by norm_cast)) hB0
  have hu₁ : ∀ τ s, euclidNorm (R₁ τ s) = 1 := fun τ s => gl_euclidNorm_normalize (hA0 (τ, s))
  have hu₂ : ∀ τ s, euclidNorm (R₂ τ s) = 1 := fun τ s => gl_euclidNorm_normalize (hB0 (τ, s))
  have hne : ∀ τ s t, R₁ τ s ≠ R₂ τ t := by
    intro τ s t h
    have h1 := gl_eq_smul_of_normalize (hA0 (τ, s)) h
    refine (hsep ε hε hlt _ (hσ τ) s t).2
      (euclidNorm (Γ (σ τ) s) * (euclidNorm (Γ (σ τ) t + ε • E (σ τ) t))⁻¹)
      (mul_pos (gl_euclidNorm_pos (hA0 (τ, s))) (inv_pos.2 (gl_euclidNorm_pos (hB0 (τ, t))))) ?_
    rw [mul_smul]; exact h1
  -- a common pole
  have hl : ContDiff ℝ ∞ (fun v : Plane => ((v 0, v 1) : ℝ × ℝ)) := by fun_prop
  have hdiff : ∀ {R : ℝ → ℝ → R4}, ContDiff ℝ 2 (Function.uncurry R) →
      Differentiable ℝ (fun v : Plane => R (v 0) (v 1)) := fun {R} hR =>
    (hR.differentiable (by norm_num)).comp (hl.differentiable (by simp))
  have hex : ∃ N : R4, euclidNorm N = 1 ∧ (∀ τ s, R₁ τ s ≠ N) ∧ ∀ τ s, R₂ τ s ≠ N := by
    have hU := measure_union_null (sf_cone_null _ (hdiff hR₁)) (sf_cone_null _ (hdiff hR₂))
    have hnon : (({M : R4 | ∃ (c : ℝ) (v : Plane), M = c • R₁ (v 0) (v 1)} ∪
        {M : R4 | ∃ (c : ℝ) (v : Plane), M = c • R₂ (v 0) (v 1)})ᶜ).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
      have hpos := isOpen_univ.measure_pos (volume : Measure R4) univ_nonempty
      rw [← hemp, hU] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨M, hM⟩ := hnon
    have hM0 : M ≠ 0 := fun h0 => hM (Or.inl ⟨0, 0, by simp [h0]⟩)
    have hMM := gl_eq_smul_of_normalize hM0 rfl
    refine ⟨radialNormalize M, gl_euclidNorm_normalize hM0, fun τ s h => ?_, fun τ s h => ?_⟩
    · exact hM (Or.inl ⟨euclidNorm M, ![τ, s], by simpa [h] using hMM⟩)
    · exact hM (Or.inr ⟨euclidNorm M, ![τ, s], by simpa [h] using hMM⟩)
  obtain ⟨N, hN, hN₁, hN₂⟩ := hex
  have hNN : dot4 N N = 1 := gl_dot4_self_of_unit hN
  have hA : ContDiff ℝ 2 (Function.uncurry fun τ s => stereographicFrom N (R₁ τ s)) :=
    gl_contDiff_stereo N hR₁ fun p => tw_one_sub_dot_ne hN (hu₁ _ _) (hN₁ _ _)
  have hB : ContDiff ℝ 2 (Function.uncurry fun τ s => stereographicFrom N (R₂ τ s)) :=
    gl_contDiff_stereo N hR₂ fun p => tw_one_sub_dot_ne hN (hu₂ _ _) (hN₂ _ _)
  have p₁ : ∀ τ s, R₁ τ (s + 1) = R₁ τ s := fun τ s => by simp only [R₁, hΓper]
  have p₂ : ∀ τ s, R₂ τ (s + 1) = R₂ τ s := fun τ s => by simp only [R₂, hΓper, hEper]
  have h := gl_gauss_homotopy N _ _ hA hB (fun τ s => congrArg _ (p₁ τ s))
    (fun τ t => congrArg _ (p₂ τ t))
    (fun τ s t => by rw [gl_dot4_sub_left, gl_stereo_dot_N hNN, gl_stereo_dot_N hNN, sub_zero])
    (fun τ s t => tw_stereo_ne hN (hu₁ τ s) (hu₂ τ t) (hN₁ τ s) (hN₂ τ t) (hne τ s t))
  have hG : gaussLinkingIntegral N (R₁ 0) (R₂ 0) = gaussLinkingIntegral N (R₁ 1) (R₂ 1) := by
    rw [tw_gauss_eq_G, tw_gauss_eq_G]
    exact congrArg (fun x => (4 * Real.pi)⁻¹ * x) h
  have e₁ : ∀ i, σ i = i → R₁ i = fun s => radialNormalize (Γ i s) := fun i hi => by
    funext s; simp only [R₁, hi]
  have e₂ : ∀ i, σ i = i → R₂ i = fun s => radialNormalize (Γ i s + ε • E i s) := fun i hi => by
    funext s; simp only [R₂, hi]
  rw [← e₁ 0 hσ0, ← e₂ 0 hσ0] at hn
  rw [← e₁ 1 hσ1, ← e₂ 1 hσ1]
  have hs : ∀ {R : ℝ → ℝ → R4}, ContDiff ℝ 2 (Function.uncurry R) → ContDiff ℝ 2 (R 1) :=
    fun {R} hR => hR.comp (contDiff_const.prodMk contDiff_id)
  refine isLinkingNumber_of_gaussLinkingIntegral_eq _ _ (hs hR₁) (hs hR₂) (p₁ 1) (p₂ 1) (hu₁ 1)
    (hu₂ 1) (hne 1) N hN (fun s => ⟨hN₁ 1 s, hN₂ 1 s⟩) n ?_
  rw [← hG]
  exact hn.2 N hN fun s => ⟨hN₁ 0 s, hN₂ 0 s⟩

end HryniewiczCriterion
end

open HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

private theorem solution (Γ E : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hE : ContDiff ℝ ∞ (Function.uncurry E))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hEper : ∀ τ s, E τ (s + 1) = E τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s, E τ s]) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ n : ℤ,
      IsLinkingNumber (fun s => radialNormalize (Γ 0 s))
        (fun s => radialNormalize (Γ 0 s + ε • E 0 s)) n →
      IsLinkingNumber (fun s => radialNormalize (Γ 1 s))
        (fun s => radialNormalize (Γ 1 s + ε • E 1 s)) n :=
  HryniewiczCriterion.isLinkingNumber_pushOff_of_isotopy_aux Γ E hΓ hE hΓper hEper hinj hli

end
end
end
end
end
end
end
end
end
end

namespace HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

/-- Linking numbers with a push-off under a framed isotopy. -/
theorem isLinkingNumber_pushOff_of_isotopy (Γ E : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hE : ContDiff ℝ ∞ (Function.uncurry E))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hEper : ∀ τ s, E τ (s + 1) = E τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s, E τ s]) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ n : ℤ,
      IsLinkingNumber (fun s => radialNormalize (Γ 0 s))
        (fun s => radialNormalize (Γ 0 s + ε • E 0 s)) n →
      IsLinkingNumber (fun s => radialNormalize (Γ 1 s))
        (fun s => radialNormalize (Γ 1 s + ε • E 1 s)) n := by
  first
  | exact _root_.solution Γ E hΓ hE hΓper hEper hinj hli
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
