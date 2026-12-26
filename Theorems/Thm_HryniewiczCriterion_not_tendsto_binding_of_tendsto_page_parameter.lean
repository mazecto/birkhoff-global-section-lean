import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Theorems.Thm_HryniewiczCriterion_exists_hamiltonianFlow
import Theorems.Thm_HasStrictFDerivAt_tendsto_smul_sub
import Theorems.Thm_HryniewiczCriterion_exists_fderiv_page_eq_of_tendsto_smul_sub
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_mulVec_xiCoords
import Theorems.Thm_HryniewiczCriterion_div_two_pi_mem_windingInterval_linearizedXiPath
import Theorems.Thm_HryniewiczCriterion_linearizedFlow_solution_eq
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_isSymplecticPath
import Theorems.Thm_HryniewiczCriterion_windingInterval_narrow
import Theorems.Thm_HryniewiczCriterion_czIndexOfPath_ge_three_iff
import Theorems.Thm_HryniewiczCriterion_disk_conormal_xi_winding_eq_one
import Theorems.Thm_HryniewiczCriterion_isPrime_of_injOn_closedUnitDisk
import Theorems.Thm_HryniewiczCriterion_fderiv_apply_fderiv_eq_zero_of_image_closedUnitDisk
import Theorems.Thm_HryniewiczCriterion_xiCoords_reebProjection_fderiv_circlePoint
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.Order.Floor

section


open HryniewiczCriterion
open scoped ContDiff
open scoped ContDiff Topology
open Filter
open Filter Topology

namespace HryniewiczCriterion

/-- `e i` is the `i`-th standard basis vector of `ℝ⁴`. -/
private lemma clm_apply_eq_sum (L : R4 →L[ℝ] ℝ) (v : R4) :
    L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) +
      v 2 * L (Pi.single 2 1) + v 3 * L (Pi.single 3 1) := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : R4) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_smul, Fin.sum_univ_four, smul_eq_mul]

/-- The linear map `L ↦ J ∇L`: `jvec L = (-L e₁, L e₀, -L e₃, L e₂)`. -/
private noncomputable def jvec : (R4 →L[ℝ] ℝ) →L[ℝ] R4 :=
  ContinuousLinearMap.pi fun i =>
    ![-(ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1 : R4)),
      ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1 : R4),
      -(ContinuousLinearMap.apply ℝ ℝ (Pi.single 3 1 : R4)),
      ContinuousLinearMap.apply ℝ ℝ (Pi.single 2 1 : R4)] i

private lemma jvec_apply (L : R4 →L[ℝ] ℝ) :
    jvec L = ![-L (Pi.single 1 1), L (Pi.single 0 1), -L (Pi.single 3 1), L (Pi.single 2 1)] := by
  ext i; fin_cases i <;> simp [jvec]

private lemma hamiltonianVectorField_eq (H : R4 → ℝ) :
    hamiltonianVectorField H = fun y => jvec (fderiv ℝ H y) := by
  funext y; rw [jvec_apply]; rfl

private lemma omega0_jvec_left (L : R4 →L[ℝ] ℝ) (q : R4) : omega0 (jvec L) q = -L q := by
  rw [clm_apply_eq_sum L q, jvec_apply]; simp [omega0]; ring

private lemma omega0_jvec_right (L : R4 →L[ℝ] ℝ) (p : R4) : omega0 p (jvec L) = L p := by
  rw [clm_apply_eq_sum L p, jvec_apply]; simp [omega0] <;> ring

private lemma apply_jvec_add (L M : R4 →L[ℝ] ℝ) : L (jvec M) + M (jvec L) = 0 := by
  rw [clm_apply_eq_sum L, clm_apply_eq_sum M, jvec_apply, jvec_apply]; simp; ring

private lemma apply_jvec_self (L : R4 →L[ℝ] ℝ) : L (jvec L) = 0 := by
  have := apply_jvec_add L L; linarith

private lemma liouvilleForm_eq (x v : R4) : liouvilleForm x v = omega0 x v / 2 := by
  simp [liouvilleForm, omega0]

private lemma omega0_antisymm (u v : R4) : omega0 u v = -omega0 v u := by
  simp [omega0]; ring

private lemma omega0_self (u : R4) : omega0 u u = 0 := by
  simp [omega0]; ring

private lemma omega0_lin_right (u a b c d : R4) (p q r s : ℝ) :
    omega0 u (p • a + q • b + r • c + s • d) =
      p * omega0 u a + q * omega0 u b + r * omega0 u c + s * omega0 u d := by
  simp [omega0]; ring

private lemma omega0_lin_left (u a b : R4) (p q : ℝ) :
    omega0 (p • a + q • b) u = p * omega0 a u + q * omega0 b u := by
  simp [omega0]; ring

private lemma omega0_smul_smul (u v : R4) (p q : ℝ) : omega0 (p • u) (q • v) = p * q * omega0 u v := by
  simp [omega0]; ring

/-- A symplectic pair `Z₁, Z₂` together with an `ω₀`-orthogonal symplectic pair `a, b`
spans `ℝ⁴`; every `v` that is `ω₀`-orthogonal to `a, b` lies in `span (Z₁, Z₂)`. -/
private lemma eq_frame_of_omega0 (Z₁ Z₂ a b v : R4) (h12 : omega0 Z₁ Z₂ = 1)
    (h1a : omega0 Z₁ a = 0) (h1b : omega0 Z₁ b = 0) (h2a : omega0 Z₂ a = 0)
    (h2b : omega0 Z₂ b = 0) (hab : omega0 a b ≠ 0)
    (hva : omega0 v a = 0) (hvb : omega0 v b = 0) :
    v = omega0 v Z₂ • Z₁ + omega0 Z₁ v • Z₂ := by
  set w : Fin 4 → R4 := ![Z₁, Z₂, a, b] with hw
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    replace hg : g 0 • Z₁ + g 1 • Z₂ + g 2 • a + g 3 • b = 0 := by
      simpa [Fin.sum_univ_four, hw] using hg
    have e1 := congrArg (omega0 Z₁) hg
    have e2 := congrArg (omega0 Z₂) hg
    have e3 := congrArg (omega0 a) hg
    have e4 := congrArg (omega0 b) hg
    rw [omega0_lin_right] at e1 e2 e3 e4
    have z : ∀ u : R4, omega0 u 0 = 0 := fun u => by simp [omega0]
    rw [z] at e1 e2 e3 e4
    rw [omega0_self, h12, h1a, h1b] at e1
    rw [omega0_antisymm Z₂ Z₁, h12, omega0_self, h2a, h2b] at e2
    rw [omega0_antisymm a Z₁, omega0_antisymm a Z₂, h1a, h2a, omega0_self] at e3
    rw [omega0_antisymm b Z₁, omega0_antisymm b Z₂, omega0_antisymm b a, h1b, h2b,
      omega0_self] at e4
    have g1 : g 1 = 0 := by linarith
    have g0 : g 0 = 0 := by linarith
    have g3 : g 3 = 0 := by
      have : g 3 * omega0 a b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hab
    have g2 : g 2 = 0 := by
      have : g 2 * omega0 a b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hab
    intro i; fin_cases i <;> assumption
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : v ∈ Submodule.span ℝ (Set.range w) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  replace hc : c 0 • Z₁ + c 1 • Z₂ + c 2 • a + c 3 • b = v := by
    simpa [Fin.sum_univ_four, hw] using hc
  -- pair with `a` and `b` to kill the last two coefficients
  have ea : omega0 v a = c 0 * omega0 Z₁ a + c 1 * omega0 Z₂ a + c 2 * omega0 a a +
      c 3 * omega0 b a := by
    rw [← hc, omega0_antisymm, omega0_lin_right]
    rw [omega0_antisymm a Z₁, omega0_antisymm a Z₂, omega0_antisymm a b, omega0_self]; ring
  have eb : omega0 v b = c 0 * omega0 Z₁ b + c 1 * omega0 Z₂ b + c 2 * omega0 a b +
      c 3 * omega0 b b := by
    rw [← hc, omega0_antisymm, omega0_lin_right]
    rw [omega0_antisymm b Z₁, omega0_antisymm b Z₂, omega0_antisymm b a, omega0_self]; ring
  rw [h1a, h2a, omega0_self, omega0_antisymm b a, hva] at ea
  rw [h1b, h2b, omega0_self, hvb] at eb
  have c3 : c 3 = 0 := by
    have : c 3 * omega0 a b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hab
  have c2 : c 2 = 0 := by
    have : c 2 * omega0 a b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hab
  have hv2 : v = c 0 • Z₁ + c 1 • Z₂ := by rw [← hc, c2, c3]; simp
  have k0 : omega0 v Z₂ = c 0 := by
    rw [hv2, omega0_lin_left, omega0_self, h12]; ring
  have k1 : omega0 Z₁ v = c 1 := by
    rw [hv2, omega0_antisymm, omega0_lin_left, omega0_self, omega0_antisymm Z₂ Z₁, h12]; ring
  rw [k0, k1]; exact hv2

/-- In the situation of `eq_frame_of_omega0`, `ω₀` on two such vectors is the
determinant of their `(Z₁, Z₂)`-coordinates. -/
private lemma omega0_eq_det_of_frame (Z₁ Z₂ a b v w : R4) (h12 : omega0 Z₁ Z₂ = 1)
    (h1a : omega0 Z₁ a = 0) (h1b : omega0 Z₁ b = 0) (h2a : omega0 Z₂ a = 0)
    (h2b : omega0 Z₂ b = 0) (hab : omega0 a b ≠ 0)
    (hva : omega0 v a = 0) (hvb : omega0 v b = 0)
    (hwa : omega0 w a = 0) (hwb : omega0 w b = 0) :
    omega0 v w = omega0 v Z₂ * omega0 Z₁ w - omega0 w Z₂ * omega0 Z₁ v := by
  have hv := eq_frame_of_omega0 Z₁ Z₂ a b v h12 h1a h1b h2a h2b hab hva hvb
  have hw := eq_frame_of_omega0 Z₁ Z₂ a b w h12 h1a h1b h2a h2b hab hwa hwb
  set p := omega0 v Z₂; set q := omega0 Z₁ v
  set r := omega0 w Z₂; set s := omega0 Z₁ w
  rw [hv, hw]
  simp only [omega0] at h12 ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (p * s - r * q) * h12

end HryniewiczCriterion

namespace HryniewiczCriterion

variable {H : R4 → ℝ}

private lemma contDiff_fderiv_of_smooth (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (fderiv ℝ H) :=
  hH.fderiv_right le_rfl

private lemma contDiff_fderiv2_of_smooth (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ H)) :=
  (contDiff_fderiv_of_smooth hH).fderiv_right le_rfl

private lemma hasFDerivAt_hvf (hH : ContDiff ℝ ∞ H) (y : R4) :
    HasFDerivAt (hamiltonianVectorField H) (jvec.comp (fderiv ℝ (fderiv ℝ H) y)) y := by
  rw [hamiltonianVectorField_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ H) y :=
    (contDiff_fderiv_of_smooth hH).differentiable (by simp) y
  exact jvec.hasFDerivAt.comp y hd.hasFDerivAt

private lemma fderiv_hvf (hH : ContDiff ℝ ∞ H) (y : R4) :
    fderiv ℝ (hamiltonianVectorField H) y = jvec.comp (fderiv ℝ (fderiv ℝ H) y) :=
  (hasFDerivAt_hvf hH y).fderiv

private lemma D2_symm (hH : ContDiff ℝ ∞ H) (y v w : R4) :
    fderiv ℝ (fderiv ℝ H) y v w = fderiv ℝ (fderiv ℝ H) y w v :=
  hH.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top) v w

private lemma contDiff_hvf (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamiltonianVectorField H) := by
  rw [hamiltonianVectorField_eq]
  exact jvec.contDiff.comp (contDiff_fderiv_of_smooth hH)

/-- Bootstrapping: a solution of `f' = g` with `g` as smooth as `f` is `C^∞`. -/
private lemma contDiff_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ n : ℕ, ContDiff ℝ n f → ContDiff ℝ n g) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt)
  | succ n ih =>
    have hd : deriv f = g := funext fun t => (hf t).deriv
    have h := contDiff_succ_iff_deriv (𝕜 := ℝ) (f := f) (n := (n : ℕ∞ω))
    push_cast
    refine h.2 ⟨fun t => (hf t).differentiableAt, by simp, ?_⟩
    rw [hd]; exact hg n ih

private lemma trajectory_contDiff (hH : ContDiff ℝ ∞ H) {x : ℝ → R4} (hx : IsTrajectory H x) :
    ContDiff ℝ ∞ x :=
  contDiff_of_hasDerivAt hx.1 fun n hn =>
    ((contDiff_hvf hH).of_le (by exact_mod_cast le_top)).comp hn

private lemma linearizedFlow_contDiff (hH : ContDiff ℝ ∞ H) {x : ℝ → R4} (hx : IsTrajectory H x)
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H x Y) : ContDiff ℝ ∞ Y := by
  refine contDiff_of_hasDerivAt hY.2 fun n hn => ?_
  have hA : ContDiff ℝ ∞ fun t => fderiv ℝ (hamiltonianVectorField H) (x t) := by
    simp_rw [fderiv_hvf hH]
    exact contDiff_const.clm_comp
      ((contDiff_fderiv2_of_smooth hH).comp (trajectory_contDiff hH hx))
  exact (hA.of_le (by exact_mod_cast le_top)).clm_comp hn

private lemma linearizedFlow_hasDerivAt (hH : ContDiff ℝ ∞ H) {x : ℝ → R4}
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H x Y) (u : R4) (t : ℝ) :
    HasDerivAt (fun t => Y t u) (jvec (fderiv ℝ (fderiv ℝ H) (x t) (Y t u))) t := by
  have h := (hY.2 t).clm_apply (hasDerivAt_const t u)
  simpa [fderiv_hvf hH] using h

/-- The linearized Hamiltonian flow is symplectic. -/
private lemma omega0_linearizedFlow (hH : ContDiff ℝ ∞ H) {x : ℝ → R4}
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H x Y) (u v : R4) (t : ℝ) :
    omega0 (Y t u) (Y t v) = omega0 u v := by
  set g : ℝ → ℝ := fun t => omega0 (Y t u) (Y t v) with hg
  have hder : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h := fun i => hasDerivAt_pi.1 (linearizedFlow_hasDerivAt hH hY u s) i
    have k := fun i => hasDerivAt_pi.1 (linearizedFlow_hasDerivAt hH hY v s) i
    have key := ((((h 0).mul (k 1)).sub ((h 1).mul (k 0))).add ((h 2).mul (k 3))).sub
      ((h 3).mul (k 2))
    have hval : omega0 (jvec (fderiv ℝ (fderiv ℝ H) (x s) (Y s u))) (Y s v) +
        omega0 (Y s u) (jvec (fderiv ℝ (fderiv ℝ H) (x s) (Y s v))) = 0 := by
      rw [omega0_jvec_left, omega0_jvec_right, D2_symm hH]; ring
    have key2 := key.congr_of_eventuallyEq (f₁ := g)
      (Filter.Eventually.of_forall fun r => by simp [hg, omega0])
    exact key2.congr_deriv (by rw [← hval]; simp only [omega0]; ring)
  have hc := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0
  simp only [hg] at hc
  rw [hc, hY.1]; rfl

/-- The linearized flow preserves `dH`: it maps `T_{x(0)} S` to `T_{x(t)} S`. -/
private lemma dH_linearizedFlow (hH : ContDiff ℝ ∞ H) {x : ℝ → R4} (hx : IsTrajectory H x)
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H x Y) (v : R4) (t : ℝ) :
    fderiv ℝ H (x t) (Y t v) = fderiv ℝ H (x 0) v := by
  set f : ℝ → ℝ := fun t => fderiv ℝ H (x t) (Y t v) with hf
  have hder : ∀ s, HasDerivAt f 0 s := by
    intro s
    have hd : DifferentiableAt ℝ (fderiv ℝ H) (x s) :=
      (contDiff_fderiv_of_smooth hH).differentiable (by simp) (x s)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt s (hx.1 s)
    have h2 := h1.clm_apply (linearizedFlow_hasDerivAt hH hY v s)
    refine h2.congr_deriv ?_
    rw [hamiltonianVectorField_eq, Function.comp_apply]
    rw [D2_symm hH, add_comm]
    exact apply_jvec_add _ _
  have hc := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0
  simp only [hf] at hc
  rw [hc, hY.1]; rfl

end HryniewiczCriterion

namespace HryniewiczCriterion

variable {H : R4 → ℝ}

/-! ### Pointwise frame identities -/

private lemma ne_zero_of_dH_pos {y : R4} (hy : 0 < fderiv ℝ H y y) : y ≠ 0 := by
  rintro rfl; simp at hy

private lemma dot4_pos {y : R4} (hy : y ≠ 0) : 0 < dot4 y y := by
  by_contra h
  push Not at h
  apply hy
  have hs : ∀ i, y i * y i = 0 := by
    intro i
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ y j * y j := fun j _ => mul_self_nonneg _
    have hsum : ∑ j, y j * y j = 0 := le_antisymm h (Finset.sum_nonneg hnn)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ _)
  ext i; simpa using hs i

private lemma euclidNorm_sq (y : R4) : euclidNorm y * euclidNorm y = dot4 y y := by
  have : 0 ≤ dot4 y y := Finset.sum_nonneg fun j _ => mul_self_nonneg (y j)
  exact Real.mul_self_sqrt this

private lemma dH_xiFrameRaw {y : R4} (hy : 0 < fderiv ℝ H y y) (Q : R4 → R4) :
    fderiv ℝ H y (xiFrameRaw H Q y) = 0 := by
  simp only [xiFrameRaw, map_sub, map_smul, smul_eq_mul]
  field_simp; ring

private lemma omega0_xiFrameRaw_self (Q : R4 → R4) (hQ : ∀ y, omega0 y (Q y) = 0) (y : R4) :
    omega0 y (xiFrameRaw H Q y) = 0 := by
  have := hQ y
  simp only [xiFrameRaw, omega0] at this ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination this

private lemma omega0_quatQ1 (y : R4) : omega0 y (quatQ1 y) = 0 := by
  simp [omega0, quatQ1]; ring

private lemma omega0_quatQ2 (y : R4) : omega0 y (quatQ2 y) = 0 := by
  simp [omega0, quatQ2]; ring

private lemma omega0_raw21 (y : R4) :
    omega0 (xiFrameRaw H quatQ2 y) (xiFrameRaw H quatQ1 y) = dot4 y y := by
  simp [xiFrameRaw, omega0, quatQ1, quatQ2, dot4, Fin.sum_univ_four]; ring

private lemma omega0_xiFrame12 {y : R4} (hy : 0 < fderiv ℝ H y y) :
    omega0 (xiFrame1 H y) (xiFrame2 H y) = 1 := by
  have hpos := dot4_pos (ne_zero_of_dH_pos hy)
  have hn := euclidNorm_sq y
  have hne : euclidNorm y ≠ 0 := by
    intro h; rw [h] at hn; linarith
  rw [xiFrame1, xiFrame2, omega0_smul_smul, omega0_raw21, ← hn]
  field_simp

private lemma omega0_xiFrame_y {y : R4} (Q : R4 → R4) (hQ : ∀ y, omega0 y (Q y) = 0) :
    omega0 ((euclidNorm y)⁻¹ • xiFrameRaw H Q y) y = 0 := by
  rw [omega0_antisymm]
  simp only [omega0] at *
  have := omega0_xiFrameRaw_self (H := H) Q hQ y
  simp only [omega0] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (-(euclidNorm y)⁻¹) * this

private lemma omega0_xiFrame_X {y : R4} (hy : 0 < fderiv ℝ H y y) (Q : R4 → R4) :
    omega0 ((euclidNorm y)⁻¹ • xiFrameRaw H Q y) (hamiltonianVectorField H y) = 0 := by
  rw [omega0_antisymm, hamiltonianVectorField_eq]
  simp only
  rw [omega0_jvec_left, map_smul, dH_xiFrameRaw hy]; simp

private lemma omega0_y_X (y : R4) : omega0 y (hamiltonianVectorField H y) = fderiv ℝ H y y := by
  rw [hamiltonianVectorField_eq]; exact omega0_jvec_right _ _

private lemma liouville_X (y : R4) :
    liouvilleForm y (hamiltonianVectorField H y) = fderiv ℝ H y y / 2 := by
  rw [liouvilleForm_eq, omega0_y_X]

/-! ### The Reeb projection -/

private lemma omega0_reeb_y {y : R4} (hy : 0 < fderiv ℝ H y y) (w : R4) :
    omega0 (reebProjection H y w) y = 0 := by
  have hl : liouvilleForm y (hamiltonianVectorField H y) ≠ 0 := by
    rw [liouville_X]; positivity
  have hlin : ∀ (u X : R4) (c : ℝ), liouvilleForm y (u - c • X) =
      liouvilleForm y u - c * liouvilleForm y X := by
    intro u X c; simp [liouvilleForm]; ring
  have : liouvilleForm y (reebProjection H y w) = 0 := by
    rw [reebProjection, hlin, div_mul_cancel₀ _ hl, sub_self]
  rw [omega0_antisymm, liouvilleForm_eq] at *
  linarith

private lemma dH_reeb (y w : R4) :
    fderiv ℝ H y (reebProjection H y w) = fderiv ℝ H y w := by
  rw [reebProjection, map_sub, map_smul, hamiltonianVectorField_eq]
  simp [apply_jvec_self]

private lemma omega0_X_left (y w : R4) :
    omega0 (hamiltonianVectorField H y) w = -fderiv ℝ H y w := by
  rw [hamiltonianVectorField_eq]; exact omega0_jvec_left _ _

private lemma omega0_reeb_X (y w : R4) (hw : fderiv ℝ H y w = 0) :
    omega0 (reebProjection H y w) (hamiltonianVectorField H y) = 0 := by
  rw [omega0_antisymm, omega0_X_left, dH_reeb, hw]; simp

private lemma omega0_reeb_reeb (y v w : R4) (hv : fderiv ℝ H y v = 0) (hw : fderiv ℝ H y w = 0) :
    omega0 (reebProjection H y v) (reebProjection H y w) = omega0 v w := by
  have h1 := omega0_X_left (H := H) y v
  have h2 := omega0_X_left (H := H) y w
  rw [hv] at h1; rw [hw] at h2
  set X := hamiltonianVectorField H y
  set a := liouvilleForm y v / liouvilleForm y X
  set b := liouvilleForm y w / liouvilleForm y X
  have hXX := omega0_self X
  have e : omega0 (v - a • X) (w - b • X) =
      omega0 v w - b * omega0 v X - a * omega0 X w + a * b * omega0 X X := by
    simp [omega0]; ring
  rw [reebProjection, reebProjection, e, h2, hXX, omega0_antisymm v X, h1]; ring

/-! ### Smoothness -/

private lemma cd_omega0 {p q : ℝ → R4} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun τ => omega0 (p τ) (q τ)) := by
  have h := fun i => contDiff_pi.1 hp i
  have k := fun i => contDiff_pi.1 hq i
  simp only [omega0]
  exact ((((h 0).mul (k 1)).sub ((h 1).mul (k 0))).add ((h 2).mul (k 3))).sub
    ((h 3).mul (k 2))

private lemma cd_dH (hH : ContDiff ℝ ∞ H) {c v : ℝ → R4} (hc : ContDiff ℝ ∞ c)
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun τ => fderiv ℝ H (c τ) (v τ)) :=
  ((contDiff_fderiv_of_smooth hH).comp hc).clm_apply hv

private lemma cd_quatQ1 {c : ℝ → R4} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun τ => quatQ1 (c τ)) := by
  have h := fun i => contDiff_pi.1 hc i
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [quatQ1] <;> first | exact h _ | exact (h _).neg

private lemma cd_quatQ2 {c : ℝ → R4} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun τ => quatQ2 (c τ)) := by
  have h := fun i => contDiff_pi.1 hc i
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [quatQ2] <;> first | exact h _ | exact (h _).neg

private lemma cd_xiFrame (hH : ContDiff ℝ ∞ H) {c : ℝ → R4} (hc : ContDiff ℝ ∞ c)
    (hpos : ∀ τ, 0 < fderiv ℝ H (c τ) (c τ)) (Q : R4 → R4)
    (hQ : ContDiff ℝ ∞ (fun τ => Q (c τ))) :
    ContDiff ℝ ∞ (fun τ => (euclidNorm (c τ))⁻¹ • xiFrameRaw H Q (c τ)) := by
  have hraw : ContDiff ℝ ∞ (fun τ => xiFrameRaw H Q (c τ)) :=
    hQ.sub (((cd_dH hH hc hQ).div (cd_dH hH hc hc) fun τ => (hpos τ).ne').smul hc)
  have hdot : ContDiff ℝ ∞ (fun τ => dot4 (c τ) (c τ)) := by
    have h := fun i => contDiff_pi.1 hc i
    simp only [dot4, Fin.sum_univ_four]
    exact ((((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))).add
      ((h 3).mul (h 3))
  have hdne : ∀ τ, dot4 (c τ) (c τ) ≠ 0 := fun τ =>
    (dot4_pos (ne_zero_of_dH_pos (hpos τ))).ne'
  have hnorm : ContDiff ℝ ∞ (fun τ => euclidNorm (c τ)) := hdot.sqrt hdne
  have hnne : ∀ τ, euclidNorm (c τ) ≠ 0 := fun τ h => by
    have := euclidNorm_sq (c τ); rw [h] at this; exact hdne τ (by linarith)
  exact (hnorm.inv hnne).smul hraw

private lemma cd_reeb (hH : ContDiff ℝ ∞ H) {c w : ℝ → R4} (hc : ContDiff ℝ ∞ c)
    (hpos : ∀ τ, 0 < fderiv ℝ H (c τ) (c τ)) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun τ => reebProjection H (c τ) (w τ)) := by
  have hX : ContDiff ℝ ∞ (fun τ => hamiltonianVectorField H (c τ)) :=
    (contDiff_hvf hH).comp hc
  have hl1 : ContDiff ℝ ∞ (fun τ => liouvilleForm (c τ) (w τ)) := by
    simp only [liouvilleForm_eq]; exact (cd_omega0 hc hw).div_const 2
  have hl2 : ContDiff ℝ ∞ (fun τ => liouvilleForm (c τ) (hamiltonianVectorField H (c τ))) := by
    simp only [liouvilleForm_eq]; exact (cd_omega0 hc hX).div_const 2
  have hne : ∀ τ, liouvilleForm (c τ) (hamiltonianVectorField H (c τ)) ≠ 0 := fun τ => by
    rw [liouville_X]; exact (half_pos (hpos τ)).ne'
  exact hw.sub ((hl1.div hl2 hne).smul hX)

/-! ### Assembly -/

private theorem linearizedXiPath_isSymplecticPath' (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y) :
    ContDiffOn ℝ ∞ (fun t i j => linearizedXiPath H P Y t i j) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (linearizedXiPath H P Y t).det = 1) ∧
      linearizedXiPath H P Y 0 = 1 := by
  have hH := hS.1
  have hpos : ∀ t, 0 < fderiv ℝ H (P.x t) (P.x t) := fun t =>
    hS.2.2 _ (P.trajectory.2 t)
  have hx := trajectory_contDiff hH P.trajectory
  have hYc := linearizedFlow_contDiff hH P.trajectory hY
  have hx0 : 0 < fderiv ℝ H (P.x 0) (P.x 0) := hpos 0
  set E : Fin 2 → R4 := ![xiFrame1 H (P.x 0), xiFrame2 H (P.x 0)] with hE
  -- frame facts at (P.x 0)
  have hE0 : ∀ j, fderiv ℝ H (P.x 0) (E j) = 0 := by
    intro j; fin_cases j <;> simp [hE, xiFrame1, xiFrame2, map_smul, dH_xiFrameRaw hx0]
  have hEl : ∀ j, liouvilleForm (P.x 0) (E j) = 0 := by
    intro j
    rw [liouvilleForm_eq, omega0_antisymm]
    fin_cases j
    · simp [hE, xiFrame1, omega0_xiFrame_y quatQ2 omega0_quatQ2]
    · simp [hE, xiFrame2, omega0_xiFrame_y quatQ1 omega0_quatQ1]
  refine ⟨?_, ?_, ?_⟩
  · -- smoothness
    have hc : ContDiff ℝ ∞ (fun τ => P.x (P.T * τ)) := hx.comp (contDiff_const.mul contDiff_id)
    have hcpos : ∀ τ, 0 < fderiv ℝ H (P.x (P.T * τ)) (P.x (P.T * τ)) := fun τ => hpos _
    refine ContDiff.contDiffOn (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
    have hw : ContDiff ℝ ∞ (fun τ => Y (P.T * τ) (E j)) :=
      (hYc.comp (contDiff_const.mul contDiff_id)).clm_apply contDiff_const
    have hr := cd_reeb hH hc hcpos hw
    have hZ1 := cd_xiFrame hH hc hcpos quatQ2 (cd_quatQ2 hc)
    have hZ2 := cd_xiFrame hH hc hcpos quatQ1 (cd_quatQ1 hc)
    fin_cases i
    · simpa [linearizedXiPath, xiCoords, xiFrame2, hE] using cd_omega0 hr hZ2
    · simpa [linearizedXiPath, xiCoords, xiFrame1, hE] using cd_omega0 hZ1 hr
  · -- determinant
    intro τ _
    set y := P.x (P.T * τ)
    have hy := hpos (P.T * τ)
    set w : Fin 2 → R4 := fun j => Y (P.T * τ) (E j)
    have hw : ∀ j, fderiv ℝ H y (w j) = 0 := fun j => by
      simp only [w, y]; rw [dH_linearizedFlow hH P.trajectory hY, hE0]
    set r : Fin 2 → R4 := fun j => reebProjection H y (w j)
    have hdet := omega0_eq_det_of_frame (xiFrame1 H y) (xiFrame2 H y) y
      (hamiltonianVectorField H y) (r 0) (r 1) (omega0_xiFrame12 hy)
      (omega0_xiFrame_y quatQ2 omega0_quatQ2) (omega0_xiFrame_X hy quatQ2)
      (omega0_xiFrame_y quatQ1 omega0_quatQ1) (omega0_xiFrame_X hy quatQ1)
      (by rw [omega0_y_X]; exact hy.ne')
      (omega0_reeb_y hy _) (omega0_reeb_X y _ (hw 0))
      (omega0_reeb_y hy _) (omega0_reeb_X y _ (hw 1))
    have hrr : omega0 (r 0) (r 1) = 1 := by
      simp only [r]
      rw [omega0_reeb_reeb y _ _ (hw 0) (hw 1)]
      simp only [w]
      rw [omega0_linearizedFlow hH hY]
      simp [hE, omega0_xiFrame12 hx0]
    have hm : linearizedXiPath H P Y τ = Matrix.of
        ![![omega0 (r 0) (xiFrame2 H y), omega0 (r 1) (xiFrame2 H y)],
          ![omega0 (xiFrame1 H y) (r 0), omega0 (xiFrame1 H y) (r 1)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hm, Matrix.det_fin_two_of]
    linarith [hdet, hrr]
  · -- initial value
    have hr : ∀ j, reebProjection H (P.x 0) (Y 0 (E j)) = E j := by
      intro j
      rw [hY.1]
      simp [reebProjection, hEl j]
    ext i j
    simp only [linearizedXiPath, Matrix.of_apply, mul_zero]
    rw [hr j]
    fin_cases i <;> fin_cases j <;>
      simp [xiCoords, hE, omega0_xiFrame12 hx0, omega0_self, Matrix.one_apply,
        omega0_antisymm (xiFrame2 H (P.x 0)) (xiFrame1 H (P.x 0))]

end HryniewiczCriterion

namespace HryniewiczCriterion

private lemma rb1_isClosed_closedUnitDisk : IsClosed closedUnitDisk :=
  isClosed_le (by fun_prop) continuous_const

private lemma rb1_isOpen_openUnitDisk : IsOpen openUnitDisk :=
  isOpen_lt (by fun_prop) continuous_const

private lemma rb1_isCompact_closedUnitDisk : IsCompact closedUnitDisk := by
  refine Metric.isCompact_of_isClosed_isBounded rb1_isClosed_closedUnitDisk ?_
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset ?_
  intro u hu
  have hu' : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

private lemma rb1_openUnitDisk_subset : openUnitDisk ⊆ closedUnitDisk := fun u hu =>
  le_of_lt (show u 0 ^ 2 + u 1 ^ 2 < 1 from hu)

/-- Every unit vector is `(cos 2πt, sin 2πt)`. -/
private lemma rb1_cos_sin (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ∃ t : ℝ, Real.cos (2 * Real.pi * t) = a ∧ Real.sin (2 * Real.pi * t) = b := by
  set z : ℂ := ⟨a, b⟩
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, ← sq, h]
  have hz : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  refine ⟨Complex.arg z / (2 * Real.pi), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (by positivity), Complex.cos_arg hz, hn, div_one]
  · rw [mul_div_cancel₀ _ (by positivity), Complex.sin_arg, hn, div_one]

/-- A point of the closed disk off the open disk is a circle point. -/
private lemma rb1_exists_circlePoint {v : Plane} (hv : v ∈ closedUnitDisk) (hv' : v ∉ openUnitDisk) :
    ∃ t, v = circlePoint t := by
  have h1 : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := hv
  have h2 : ¬ v 0 ^ 2 + v 1 ^ 2 < 1 := hv'
  obtain ⟨t, ht1, ht2⟩ := rb1_cos_sin (v 0) (v 1) (by linarith [not_lt.1 h2])
  refine ⟨t, ?_⟩
  ext j; fin_cases j
  · simp [circlePoint, ht1]
  · simp [circlePoint, ht2]

/-- `dH(x)(X_H(x)) = 0`. -/
private lemma rb1_dH_hvf (H : R4 → ℝ) (x : R4) :
    fderiv ℝ H x (hamiltonianVectorField H x) = 0 := by
  set X := hamiltonianVectorField H x
  have hX : X = ∑ i : Fin 4, X i • (Pi.single i (1 : ℝ) : R4) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hX, map_sum]
  simp only [map_smul, smul_eq_mul, Fin.sum_univ_four]
  simp [X, hamiltonianVectorField, partialDeriv]
  ring

private lemma rb1_continuous_hvf {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) :
    Continuous (hamiltonianVectorField H) := by
  have hc : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by simp)
  have hp : ∀ i, Continuous fun x => partialDeriv H x i := fun i =>
    hc.clm_apply continuous_const
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact (hp 1).neg
  · exact hp 0
  · exact (hp 3).neg
  · exact hp 2

end HryniewiczCriterion

namespace HryniewiczCriterion

private lemma bppm_circle_mem (t : ℝ) : circlePoint t ∈ unitCircle := by
  show _ = _; simp [circlePoint]

private lemma bppm_circle_contDiff : ContDiff ℝ ∞ circlePoint := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [circlePoint] <;> fun_prop

/-- No sequence of times along which the page parameter converges and the trajectory approaches
the binding. -/
private theorem bppm_seq (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (hcz : ∀ Y : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow H P.x Y →
      3 ≤ czIndexOfPath (linearizedXiPath H P Y))
    (page : ℝ → Plane → R4)
    (hsm : ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2))
    (hemb : ∀ θ, IsSmoothDiskEmbedding (page θ))
    (hpS : ∀ θ, page θ '' closedUnitDisk ⊆ energySurface H)
    (hbind : ∀ θ t, page θ (circlePoint t) = P.x (P.T * t))
    (htr : ∀ θ, ∀ u ∈ openUnitDisk,
        hamiltonianVectorField H (page θ u) ∉ Set.range (fderiv ℝ (page θ) u))
    (y : ℝ → R4) (hy : IsTrajectory H y) (Θ : ℝ → ℝ) (u : ℝ → Plane)
    (hyu : ∀ t, u t ∈ openUnitDisk ∧ page (Θ t) (u t) = y t) (θs : ℝ)
    (t : ℕ → ℝ) (hΘ : ∀ τ, Tendsto (fun n => Θ (t n + τ)) atTop (𝓝 θs))
    (hd : Tendsto (fun n => Metric.infDist (y (t n)) P.image) atTop (𝓝 0)) : False := by
  have hT := P.T_pos
  have hinj := (hemb θs).2.1
  have he := (hemb θs).1
  -- a limit point of the disk coordinates
  obtain ⟨v₀, hv₀, φ, hφ, hut⟩ := rb1_isCompact_closedUnitDisk.tendsto_subseq
    (fun n => rb1_openUnitDisk_subset (hyu (t n)).1)
  set t' : ℕ → ℝ := t ∘ φ
  have hΘ' : ∀ τ, Tendsto (fun n => Θ (t' n + τ)) atTop (𝓝 θs) := fun τ =>
    (hΘ τ).comp hφ.tendsto_atTop
  have hΘ0 : Tendsto (fun n => Θ (t' n)) atTop (𝓝 θs) := by simpa using hΘ' 0
  have hyt : Tendsto (fun n => y (t' n)) atTop (𝓝 (page θs v₀)) := by
    have := (hsm.continuous.tendsto (θs, v₀)).comp (hΘ0.prodMk_nhds hut)
    exact this.congr fun n => (hyu (t' n)).2
  have hcl : IsClosed P.image :=
    (Function.Periodic.compact_of_continuous P.periodic hT.ne'
      (trajectory_contDiff hS.1 P.trajectory).continuous).isClosed
  have hmem : page θs v₀ ∈ P.image := by
    rw [hcl.mem_iff_infDist_zero (Set.range_nonempty _)]
    exact tendsto_nhds_unique
      (((Metric.continuous_infDist_pt P.image).tendsto _).comp hyt) (hd.comp hφ.tendsto_atTop)
  obtain ⟨s₀, hs₀⟩ := hmem
  set c : ℝ := s₀ / P.T
  have hTc : P.T * c = s₀ := mul_div_cancel₀ _ hT.ne'
  have hv₀c : v₀ = circlePoint c := by
    refine hinj hv₀ (le_of_eq (bppm_circle_mem _)) ?_
    rw [hbind, hTc, hs₀]
  -- polar coordinates of the disk coordinates
  have hpol : ∀ n, ∃ s : ℝ, u (t' n) =
      Real.sqrt (u (t' n) 0 ^ 2 + u (t' n) 1 ^ 2) • circlePoint s := by
    intro n
    set q := u (t' n)
    set r := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
    have hr2 : r ^ 2 = q 0 ^ 2 + q 1 ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hr : r = 0
    · refine ⟨0, ?_⟩
      rw [hr] at hr2
      have h0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have h1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      rw [hr, zero_smul]; ext i; fin_cases i <;> simp [h0, h1]
    · obtain ⟨s, h1, h2⟩ := rb1_cos_sin (q 0 / r) (q 1 / r) (by field_simp; linarith)
      refine ⟨s, ?_⟩
      ext i; fin_cases i
      · simp [circlePoint, h1]; field_simp
      · simp [circlePoint, h2]; field_simp
  choose s hs using hpol
  set r : ℕ → ℝ := fun n => Real.sqrt (u (t' n) 0 ^ 2 + u (t' n) 1 ^ 2) with hrdef
  have hr1 : ∀ n, r n < 1 := fun n => by
    rw [hrdef]; simp only; rw [Real.sqrt_lt' one_pos, one_pow]; exact (hyu (t' n)).1
  have hrt : Tendsto r atTop (𝓝 1) := by
    have h0 := tendsto_pi_nhds.1 hut 0
    have h1 := tendsto_pi_nhds.1 hut 1
    have h := (Real.continuous_sqrt.tendsto _).comp ((h0.pow 2).add (h1.pow 2))
    have h2 : v₀ 0 ^ 2 + v₀ 1 ^ 2 = 1 := by rw [hv₀c]; exact bppm_circle_mem c
    rw [h2, Real.sqrt_one] at h
    exact h
  have hvt : Tendsto (fun n => circlePoint (s n)) atTop (𝓝 v₀) := by
    have h := (hrt.inv₀ one_ne_zero).smul hut
    rw [inv_one, one_smul] at h
    refine h.congr' ?_
    filter_upwards [hrt.eventually_ne one_ne_zero] with n hn
    show (r n)⁻¹ • u (t' n) = _
    conv_lhs => rw [hs n]
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  set k : ℕ → ℝ := fun n => (1 - r n)⁻¹
  have hk : ∀ n, 0 ≤ k n := fun n => inv_nonneg.2 (by linarith [hr1 n])
  have hdiff : ∀ n, k n • (u (t' n) - circlePoint (s n)) = -circlePoint (s n) := by
    intro n
    have hne : 1 - r n ≠ 0 := by linarith [hr1 n]
    have h1 : u (t' n) - circlePoint (s n) = (-(1 - r n)) • circlePoint (s n) := by
      conv_lhs => rw [hs n]
      show r n • _ - _ = _
      module
    rw [h1, smul_smul]
    simp only [k]
    rw [mul_neg, inv_mul_cancel₀ hne, neg_one_smul]
  -- the rescaled displacement
  set p : R4 := page θs v₀
  set D : Plane →L[ℝ] R4 := fderiv ℝ (page θs) v₀
  set W : R4 := D (-v₀)
  have hxt : Tendsto (fun n => P.x (P.T * s n)) atTop (𝓝 p) := by
    have := (hsm.continuous.tendsto (θs, v₀)).comp (hΘ0.prodMk_nhds hvt)
    exact this.congr fun n => hbind _ _
  have hW : Tendsto (fun n => k n • (y (t' n) - P.x (P.T * s n))) atTop (𝓝 W) := by
    have hst := (hsm.contDiffAt (x := (θs, v₀))).hasStrictFDerivAt (by simp)
    have h := HasStrictFDerivAt.tendsto_smul_sub hst
      (a := fun n => (Θ (t' n), u (t' n))) (b := fun n => (Θ (t' n), circlePoint (s n))) (c := k)
      (w := ((0 : ℝ), -v₀)) (hΘ0.prodMk_nhds hut) (hΘ0.prodMk_nhds hvt) (by
        have : Tendsto (fun n => ((0 : ℝ), -circlePoint (s n))) atTop (𝓝 ((0 : ℝ), -v₀)) :=
          tendsto_const_nhds.prodMk_nhds hvt.neg
        refine this.congr fun n => ?_
        rw [← hdiff n]; simp)
    have hDe : D = (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θs, v₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ Plane) :=
      (((hsm.differentiable (by simp)) (θs, v₀)).hasFDerivAt.comp v₀
        (hasFDerivAt_prodMk_right θs v₀)).fderiv
    have hWe : W = fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θs, v₀) ((0 : ℝ), -v₀) := by
      simp only [W]; rw [hDe]; rfl
    rw [hWe]
    refine h.congr fun n => ?_
    simp only []
    rw [(hyu (t' n)).2, hbind]
  -- the flow
  obtain ⟨Φ, hΦ, -, hΦy⟩ := exists_hamiltonianFlow H hS
  have hpx : p = P.x (P.T * c) := by rw [hTc]; exact hs₀.symm
  have hcone : ∀ τ : ℝ, ∃ a : Plane, fderiv ℝ (page θs) (circlePoint (c + τ / P.T)) a =
      fderiv ℝ (Φ τ) p W ∧
      a 0 * circlePoint (c + τ / P.T) 0 + a 1 * circlePoint (c + τ / P.T) 1 ≤ 0 := by
    intro τ
    have hΦτ : ContDiff ℝ ∞ (Φ τ) := hΦ.comp (contDiff_const.prodMk contDiff_id)
    have hlim : page θs (circlePoint (c + τ / P.T)) = Φ τ p := by
      rw [hbind, hpx, (hΦy P.x P.trajectory).1]
      congr 1; field_simp
    have e1 : ∀ n, Φ τ (y (t' n)) = page (Θ (t' n + τ)) (u (t' n + τ)) := fun n => by
      rw [(hΦy y hy).1, (hyu _).2]
    have e2 : ∀ n, Φ τ (P.x (P.T * s n)) =
        page (Θ (t' n + τ)) (circlePoint (s n + τ / P.T)) := fun n => by
      rw [(hΦy P.x P.trajectory).1, hbind]
      congr 1; field_simp
    have hmain := HasStrictFDerivAt.tendsto_smul_sub
      ((hΦτ.contDiffAt (x := p)).hasStrictFDerivAt (by simp)) hyt hxt hW
    refine exists_fderiv_page_eq_of_tendsto_smul_sub hsm hinj (le_of_eq (bppm_circle_mem _))
      ((hemb θs).2.2 _ (le_of_eq (bppm_circle_mem _))) (hΘ' τ)
      (fun n => rb1_openUnitDisk_subset (hyu (t' n + τ)).1)
      (fun n => bppm_circle_mem (s n + τ / P.T)) ?_ ?_ hk ?_
    · rw [hlim]
      exact ((hΦτ.continuous.tendsto p).comp hyt).congr e1
    · rw [hlim]
      exact ((hΦτ.continuous.tendsto p).comp hxt).congr e2
    · refine hmain.congr fun n => ?_
      rw [e1, e2]
  -- the corresponding solution of the linearized equation along `P`
  set Y : ℝ → (R4 →L[ℝ] R4) := fun t => fderiv ℝ (Φ t) (P.x 0)
  have hY : IsLinearizedFlow H P.x Y := (hΦy P.x P.trajectory).2
  set z : ℝ → R4 := fun t => fderiv ℝ (Φ (t - P.T * c)) p W with hzdef
  have hshift : IsTrajectory H (fun t => P.x (t + P.T * c)) :=
    ⟨fun t => (P.trajectory.1 (t + P.T * c)).comp_add_const t (P.T * c),
      fun t => P.trajectory.2 _⟩
  have hY' : IsLinearizedFlow H (fun t => P.x (t + P.T * c)) (fun t => fderiv ℝ (Φ t) p) := by
    have := (hΦy _ hshift).2
    simp only [zero_add] at this
    rwa [← hpx] at this
  have hz : ∀ t, z t = Y t (z 0) := by
    refine linearizedFlow_solution_eq H Set.univ isOpen_univ hS.1.contDiffOn P.x (fun _ => trivial)
      Y hY z fun t => ?_
    have h := ((hY'.2 (t - P.T * c)).comp_sub_const t (P.T * c)).clm_apply (hasDerivAt_const t W)
    simpa [hzdef] using h
  have hzc : z (P.T * c) = W := by
    have h0 : fderiv ℝ (Φ 0) p = ContinuousLinearMap.id ℝ R4 := hY'.1
    simp [hzdef, h0]
  have hcone' : ∀ τ : ℝ, ∃ a : Plane, fderiv ℝ (page θs) (circlePoint τ) a = z (P.T * τ) ∧
      a 0 * circlePoint τ 0 + a 1 * circlePoint τ 1 ≤ 0 := by
    intro τ
    have h := hcone (P.T * τ - P.T * c)
    have e : c + (P.T * τ - P.T * c) / P.T = τ := by field_simp; ring
    rwa [e] at h
  choose a ha ha0 using hcone'
  -- the conormal of the limit page
  have hP : P.IsPrime := isPrime_of_injOn_closedUnitDisk P hinj (hbind θs)
  have hbd : page θs '' unitCircle = P.image := by
    ext q; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨s, h1, h2⟩ := rb1_cos_sin (w 0) (w 1) hw
      have : w = circlePoint s := by ext i; fin_cases i <;> simp [circlePoint, h1, h2]
      rw [this, hbind]; exact ⟨_, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨circlePoint (s / P.T), bppm_circle_mem _, by rw [hbind, mul_div_cancel₀ _ hT.ne']⟩
  have hcper : ∀ s, circlePoint (s + 1) = circlePoint s := by
    intro s
    have : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
    simp [circlePoint, this]
  obtain ⟨ρ, θ, -, hθc, hρ, -, hθ1, hN⟩ := disk_conormal_xi_winding_eq_one H hS P hP (page θs)
    (hemb θs) (hpS θs) hbd (htr θs) circlePoint bppm_circle_contDiff hcper bppm_circle_mem (hbind θs)
  have hco : ∀ τ b, xiCoords H (P.x (P.T * τ)) (reebProjection H (P.x (P.T * τ))
      (fderiv ℝ (page θs) (circlePoint τ) b)) =
      (-(b 0 * circlePoint τ 0 + b 1 * circlePoint τ 1) * ρ τ) • rotationVector (θ τ + Real.pi) :=
    fun τ b => xiCoords_reebProjection_fderiv_circlePoint hS P he (hbind θs) (hN τ) b
  have hcz' : ∀ τ, xiCoords H (P.x (P.T * τ)) (reebProjection H (P.x (P.T * τ))
      (Y (P.T * τ) (z 0))) =
      (-(a τ 0 * circlePoint τ 0 + a τ 1 * circlePoint τ 1) * ρ τ) •
        rotationVector (θ τ + Real.pi) := fun τ => by
    rw [← hz, ← ha τ]; exact hco τ (a τ)
  have hw : fderiv ℝ H (P.x 0) (z 0) = 0 := by
    have h := fderiv_apply_fderiv_eq_zero_of_image_closedUnitDisk hS.1 he (hpS θs) 0 (a 0)
    rw [ha 0, hbind, mul_zero] at h; exact h
  have hne : -(a 0 0 * circlePoint 0 0 + a 0 1 * circlePoint 0 1) * ρ 0 ≠ 0 := by
    intro h0
    have h1 := hcz' 0
    rw [h0, zero_smul, ← hz, mul_zero] at h1
    have h2 := linearizedXiPath_mulVec_xiCoords H hS P Y hY (z 0) hw c
    rw [h1, Matrix.mulVec_zero, ← hz, hzc] at h2
    have h3 := hco c (-v₀)
    rw [← hv₀c] at h3
    rw [← h2] at h3
    have h4 : v₀ 0 ^ 2 + v₀ 1 ^ 2 = 1 := by rw [hv₀c]; exact bppm_circle_mem c
    have h5 : -((-v₀) 0 * v₀ 0 + (-v₀) 1 * v₀ 1) * ρ c = ρ c := by
      simp only [Pi.neg_apply]; linear_combination ρ c * h4
    rw [h5] at h3
    have c0 := congrFun h3 0
    have c1 := congrFun h3 1
    simp [rotationVector, (hρ c).ne'] at c0 c1
    have := Real.sin_sq_add_cos_sq (θ c)
    rw [c0, c1] at this; norm_num at this
  have hone := div_two_pi_mem_windingInterval_linearizedXiPath H hS P Y hY (z 0) hw
    (fun τ => θ τ + Real.pi)
    (fun τ => -(a τ 0 * circlePoint τ 0 + a τ 1 * circlePoint τ 1) * ρ τ)
    ((hθc.continuous.add continuous_const).continuousOn)
    (fun τ _ => mul_nonneg (by linarith [ha0 τ]) (hρ τ).le) hne (fun τ _ => hcz' τ)
  have h1 : (θ 1 + Real.pi - (θ 0 + Real.pi)) / (2 * Real.pi) = 1 := by
    have := hθ1 0
    rw [zero_add] at this
    rw [this]; field_simp; ring
  simp only [h1] at hone
  obtain ⟨hsm', hdet, hid⟩ := linearizedXiPath_isSymplecticPath H hS P Y hY
  obtain ⟨α, β, hαβ, hI, hlen⟩ := windingInterval_narrow _ hsm' hdet hid
  exact lt_irrefl _ ((czIndexOfPath_ge_three_iff _ α β hαβ hI (by linarith)).1 (hcz Y hY) 1 hone)

private theorem bppm_main (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (hcz : ∀ Y : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow H P.x Y →
      3 ≤ czIndexOfPath (linearizedXiPath H P Y))
    (page : ℝ → Plane → R4)
    (hob : ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' closedUnitDisk ⊆ energySurface H) ∧
      (∀ θ t, page θ (circlePoint t) = P.x (P.T * t)) ∧
      (∀ θ, ∀ u ∈ openUnitDisk,
        hamiltonianVectorField H (page θ u) ∉ Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ energySurface H, y ∉ P.image →
        ∃! z : ℝ × Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ openUnitDisk ∧ page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u))))
    (y : ℝ → R4) (hy : IsTrajectory H y) (Θ : ℝ → ℝ) (u : ℝ → Plane)
    (hyu : ∀ t, u t ∈ openUnitDisk ∧ page (Θ t) (u t) = y t) (θs : ℝ) :
    ¬ (Filter.Tendsto Θ Filter.atTop (nhds θs) ∧
        Filter.Tendsto (fun t => Metric.infDist (y t) P.image) Filter.atTop (nhds 0)) ∧
    ¬ (Filter.Tendsto Θ Filter.atBot (nhds θs) ∧
        Filter.Tendsto (fun t => Metric.infDist (y t) P.image) Filter.atBot (nhds 0)) := by
  obtain ⟨hsm, -, hemb, hpS, hbind, htr, -, -⟩ := hob
  have key := bppm_seq H hS P hcz page hsm hemb hpS hbind htr y hy Θ u hyu θs
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  constructor
  · rintro ⟨h1, h2⟩
    exact key (fun n => n) (fun τ => h1.comp (tendsto_atTop_add_const_right _ τ hN)) (h2.comp hN)
  · rintro ⟨h1, h2⟩
    have hN' : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hN
    exact key (fun n => -n) (fun τ => h1.comp (tendsto_atBot_add_const_right _ τ hN')) (h2.comp hN')

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (hcz : ∀ Y : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow H P.x Y →
      3 ≤ czIndexOfPath (linearizedXiPath H P Y))
    (page : ℝ → Plane → R4)
    (hob : ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' closedUnitDisk ⊆ energySurface H) ∧
      (∀ θ t, page θ (circlePoint t) = P.x (P.T * t)) ∧
      (∀ θ, ∀ u ∈ openUnitDisk,
        hamiltonianVectorField H (page θ u) ∉ Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ energySurface H, y ∉ P.image →
        ∃! z : ℝ × Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ openUnitDisk ∧ page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u))))
    (y : ℝ → R4) (hy : IsTrajectory H y) (Θ : ℝ → ℝ) (u : ℝ → Plane)
    (hyu : ∀ t, u t ∈ openUnitDisk ∧ page (Θ t) (u t) = y t) (θs : ℝ) :
    ¬ (Filter.Tendsto Θ Filter.atTop (nhds θs) ∧
        Filter.Tendsto (fun t => Metric.infDist (y t) P.image) Filter.atTop (nhds 0)) ∧
    ¬ (Filter.Tendsto Θ Filter.atBot (nhds θs) ∧
        Filter.Tendsto (fun t => Metric.infDist (y t) P.image) Filter.atBot (nhds 0)) :=
  HryniewiczCriterion.bppm_main H hS P hcz page hob y hy Θ u hyu θs

end

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.not_tendsto_binding_of_tendsto_page_parameter (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (hcz : ∀ Y : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow H P.x Y →
      3 ≤ czIndexOfPath (linearizedXiPath H P Y))
    (page : ℝ → Plane → R4)
    (hob : ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' closedUnitDisk ⊆ energySurface H) ∧
      (∀ θ t, page θ (circlePoint t) = P.x (P.T * t)) ∧
      (∀ θ, ∀ u ∈ openUnitDisk,
        hamiltonianVectorField H (page θ u) ∉ Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ energySurface H, y ∉ P.image →
        ∃! z : ℝ × Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ openUnitDisk ∧ page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u))))
    (y : ℝ → R4) (hy : IsTrajectory H y) (Θ : ℝ → ℝ) (u : ℝ → Plane)
    (hyu : ∀ t, u t ∈ openUnitDisk ∧ page (Θ t) (u t) = y t) (θs : ℝ) :
    ¬ (Filter.Tendsto Θ Filter.atTop (nhds θs) ∧
        Filter.Tendsto (fun t => Metric.infDist (y t) P.image) Filter.atTop (nhds 0)) ∧
    ¬ (Filter.Tendsto Θ Filter.atBot (nhds θs) ∧
        Filter.Tendsto (fun t => Metric.infDist (y t) P.image) Filter.atBot (nhds 0)) := by
  first
  | exact _root_.solution H hS P hcz page hob y hy Θ u hyu θs
  | (apply _root_.solution <;> assumption)
