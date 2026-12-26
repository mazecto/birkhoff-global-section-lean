import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib
import Theorems.Thm_AsymptoticOperator_linearODE_existsUnique
import Theorems.Thm_HryniewiczCriterion_exists_prime_periodicOrbit_cover
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_isSymplecticPath_of_isOpen
import Theorems.Thm_HryniewiczCriterion_trajectory_not_mem_image_of_start
import Theorems.Thm_StarShapedLevel_eventually_add_smul
import Theorems.Thm_IsLocalMin_fderiv_fderiv_apply_self_nonneg
import Theorems.Thm_Matrix_countable_pow_mulVec_eq_self
import Theorems.Thm_Function_Periodic_exists_contDiff_nonneg_hessian_pos
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_eq_zero_of_mulVec_eq
import Theorems.Thm_HryniewiczCriterion_hasDerivAt_linearizedXiPath_add_smul

section


open HryniewiczCriterion
open scoped ContDiff
open Filter Topology Set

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

variable {H : R4 → ℝ}

private theorem ndg_coords {y : R4} (hy : 0 < fderiv ℝ H y y) (w : R4) :
    xiCoords H y (reebProjection H y w) = ![omega0 w (xiFrame2 H y), omega0 (xiFrame1 H y) w] := by
  have h1 : omega0 (xiFrame1 H y) (hamiltonianVectorField H y) = 0 := omega0_xiFrame_X hy quatQ2
  have h2 : omega0 (xiFrame2 H y) (hamiltonianVectorField H y) = 0 := omega0_xiFrame_X hy quatQ1
  rw [omega0_antisymm] at h2
  have e1 : ∀ (a X Z : R4) (c : ℝ), omega0 (a - c • X) Z = omega0 a Z - c * omega0 X Z := by
    intros; simp [omega0]; ring
  have e2 : ∀ (a X Z : R4) (c : ℝ), omega0 Z (a - c • X) = omega0 Z a - c * omega0 Z X := by
    intros; simp [omega0]; ring
  rw [xiCoords, reebProjection, e1, e2, h1, neg_eq_zero.1 h2]
  simp

/-- a tangent vector is its `ξ`-part plus a multiple of `X_H` -/
private theorem ndg_decomp {y : R4} (hy : 0 < fderiv ℝ H y y) {w : R4} (hw : fderiv ℝ H y w = 0) :
    ∃ c : ℝ, w = omega0 w (xiFrame2 H y) • xiFrame1 H y + omega0 (xiFrame1 H y) w • xiFrame2 H y +
      c • hamiltonianVectorField H y := by
  have h := eq_frame_of_omega0 (xiFrame1 H y) (xiFrame2 H y) y (hamiltonianVectorField H y)
    (reebProjection H y w) (omega0_xiFrame12 hy)
    (omega0_xiFrame_y quatQ2 omega0_quatQ2) (omega0_xiFrame_X hy quatQ2)
    (omega0_xiFrame_y quatQ1 omega0_quatQ1) (omega0_xiFrame_X hy quatQ1)
    (by rw [omega0_y_X]; exact hy.ne') (omega0_reeb_y hy _) (omega0_reeb_X y _ hw)
  have hc := ndg_coords hy w
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [xiCoords, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [h0, h1] at h
  refine ⟨liouvilleForm y w / liouvilleForm y (hamiltonianVectorField H y), ?_⟩
  rw [← h, reebProjection]; simp

private theorem ndg_dH_frame {y : R4} (hy : 0 < fderiv ℝ H y y) :
    fderiv ℝ H y (xiFrame1 H y) = 0 ∧ fderiv ℝ H y (xiFrame2 H y) = 0 := by
  constructor
  · rw [xiFrame1, map_smul, dH_xiFrameRaw hy, smul_zero]
  · rw [xiFrame2, map_smul, dH_xiFrameRaw hy, smul_zero]

private theorem ndg_dH_X (y : R4) : fderiv ℝ H y (hamiltonianVectorField H y) = 0 := by
  rw [hamiltonianVectorField_eq]; exact apply_jvec_self _

private theorem ndg_omega_det {y : R4} (hy : 0 < fderiv ℝ H y y) {v w : R4} (hv : fderiv ℝ H y v = 0)
    (hw : fderiv ℝ H y w = 0) :
    omega0 v w = omega0 v (xiFrame2 H y) * omega0 (xiFrame1 H y) w -
      omega0 w (xiFrame2 H y) * omega0 (xiFrame1 H y) v := by
  have h := omega0_eq_det_of_frame (xiFrame1 H y) (xiFrame2 H y) y (hamiltonianVectorField H y)
    (reebProjection H y v) (reebProjection H y w) (omega0_xiFrame12 hy)
    (omega0_xiFrame_y quatQ2 omega0_quatQ2) (omega0_xiFrame_X hy quatQ2)
    (omega0_xiFrame_y quatQ1 omega0_quatQ1) (omega0_xiFrame_X hy quatQ1)
    (by rw [omega0_y_X]; exact hy.ne') (omega0_reeb_y hy _) (omega0_reeb_X y _ hv)
    (omega0_reeb_y hy _) (omega0_reeb_X y _ hw)
  have c1 := ndg_coords hy v
  have c2 := ndg_coords hy w
  have a0 : omega0 (reebProjection H y v) (xiFrame2 H y) = omega0 v (xiFrame2 H y) := congrFun c1 0
  have a1 : omega0 (xiFrame1 H y) (reebProjection H y v) = omega0 (xiFrame1 H y) v := congrFun c1 1
  have b0 : omega0 (reebProjection H y w) (xiFrame2 H y) = omega0 w (xiFrame2 H y) := congrFun c2 0
  have b1 : omega0 (xiFrame1 H y) (reebProjection H y w) = omega0 (xiFrame1 H y) w := congrFun c2 1
  rwa [omega0_reeb_reeb y v w hv hw, a0, a1, b0, b1] at h

end HryniewiczCriterion

namespace HryniewiczCriterion

private theorem ndg_hvf_ne_zero {H : R4 → ℝ} {y : R4} (hy : 0 < fderiv ℝ H y y) :
    hamiltonianVectorField H y ≠ 0 := by
  intro h0
  have h := omega0_y_X (H := H) y
  rw [h0] at h
  have : omega0 y 0 = 0 := by simp [omega0]
  linarith

private theorem ndg_isClosed_image {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) (P : PeriodicOrbit H) :
    IsClosed P.image := by
  have hq : Function.Periodic P.x P.T := P.periodic
  exact (hq.compact_of_continuous P.T_pos.ne'
    (trajectory_contDiff hH P.trajectory).continuous).isClosed

/-- the same orbit for a Hamiltonian with the same `1`-jet along it -/
private def ndgLift {H H' : R4 → ℝ} (R : PeriodicOrbit H)
    (h : ∀ t, H' (R.x t) = H (R.x t) ∧ fderiv ℝ H' (R.x t) = fderiv ℝ H (R.x t)) :
    PeriodicOrbit H' where
  x := R.x
  T := R.T
  T_pos := R.T_pos
  trajectory := by
    refine ⟨fun t => ?_, fun t => by rw [(h t).1]; exact R.trajectory.2 t⟩
    have hX : hamiltonianVectorField H' (R.x t) = hamiltonianVectorField H (R.x t) := by
      unfold hamiltonianVectorField partialDeriv
      rw [(h t).2]
    rw [hX]
    exact R.trajectory.1 t
  periodic := R.periodic

private theorem ndg_exists_flow {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) (P : PeriodicOrbit H) :
    ∃ Y, IsLinearizedFlow H P.x Y := by
  have hB : Continuous fun t => ContinuousLinearMap.compL ℝ R4 R4 R4
      (fderiv ℝ (hamiltonianVectorField H) (P.x t)) := by
    refine (ContinuousLinearMap.continuous _).comp ?_
    exact ((contDiff_hvf hH).continuous_fderiv (by simp)).comp
      (trajectory_contDiff hH P.trajectory).continuous
  obtain ⟨Y, hY, -⟩ := AsymptoticOperator.linearODE_existsUnique _ hB (ContinuousLinearMap.id ℝ R4)
  exact ⟨Y, hY.1, hY.2⟩

/-- a bump that vanishes on both orbits and is transversally convex at the start of the first -/
private theorem ndg_bump {H : R4 → ℝ} (hS : IsStrictlyStarShapedLevel H) (P Q : PeriodicOrbit H)
    (hP : P.IsPrime) :
    ∃ g : R4 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y ∈ P.image ∪ Q.image, g y = 0) ∧
      ∀ v, v ∉ Submodule.span ℝ {hamiltonianVectorField H (P.x 0)} →
        0 < fderiv ℝ (fderiv ℝ g) (P.x 0) v v := by
  have hH := hS.1
  have hper : Function.Periodic P.x P.T := P.periodic
  have hdv : deriv P.x 0 = hamiltonianVectorField H (P.x 0) := (P.trajectory.1 0).deriv
  have hne : deriv P.x 0 ≠ 0 := by
    rw [hdv]; exact ndg_hvf_ne_zero (hS.2.2 _ (P.trajectory.2 0))
  have hinj : ∀ t, P.x t = P.x 0 → ∃ k : ℤ, t = 0 + k * P.T := by
    intro t ht
    refine ⟨toIcoDiv P.T_pos 0 t, ?_⟩
    have h1 := toIcoMod_mem_Ico P.T_pos 0 t
    have h2 : toIcoMod P.T_pos 0 t = t - toIcoDiv P.T_pos 0 t * P.T := by
      rw [toIcoMod, zsmul_eq_mul]
    by_contra hc
    have h3 : P.x (toIcoMod P.T_pos 0 t) = P.x 0 := by rw [h2, hper.sub_int_mul_eq, ht]
    have h4 : toIcoMod P.T_pos 0 t ≠ 0 := fun h => hc (by rw [h] at h2; linarith)
    exact hP _ (lt_of_le_of_ne h1.1 (Ne.symm h4)) (by simpa using h1.2) h3
  have hgam := trajectory_contDiff hH P.trajectory
  by_cases hx : P.x 0 ∈ Q.image
  · -- the images agree
    obtain ⟨g, h1, h2, h3, h4, -, h6⟩ := hper.exists_contDiff_nonneg_hessian_pos P.T_pos hgam hinj
      hne isClosed_empty (notMem_empty _)
    refine ⟨g, h1, h2, h3, ?_, by rwa [hdv] at h6⟩
    have hsub : Q.image ⊆ P.image := by
      obtain ⟨s, hs⟩ := hx
      by_contra hc
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_subset.1 hc
      refine trajectory_not_mem_image_of_start H hH P (fun r => Q.x (r + t))
        ⟨fun r => (Q.trajectory.1 _).comp_add_const r t, fun r => Q.trajectory.2 _⟩
        (by simpa using ht) (s - t) ?_
      simp only [sub_add_cancel]
      exact ⟨0, hs.symm⟩
    rintro y (⟨t, rfl⟩ | hy)
    · exact h4 t
    · obtain ⟨t, rfl⟩ := hsub hy
      exact h4 t
  · obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := hper.exists_contDiff_nonneg_hessian_pos P.T_pos hgam hinj
      hne (ndg_isClosed_image hH Q) hx
    refine ⟨g, h1, h2, h3, ?_, by rwa [hdv] at h6⟩
    rintro y (⟨t, rfl⟩ | hy)
    · exact h4 t
    · exact h5 y hy

/-- for one prime orbit, only countably many parameters are bad -/
private theorem ndg_countable {H g : R4 → ℝ} (hS : IsStrictlyStarShapedLevel H) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ y, 0 ≤ g y) (P : PeriodicOrbit H) (hgP : ∀ t, g (P.x t) = 0)
    (hpos : ∀ v, v ∉ Submodule.span ℝ {hamiltonianVectorField H (P.x 0)} →
      0 < fderiv ℝ (fderiv ℝ g) (P.x 0) v v)
    (Ps : ∀ ε : ℝ, PeriodicOrbit (fun y => H y + ε * g y)) (hx : ∀ ε, (Ps ε).x = P.x)
    (hT : ∀ ε, (Ps ε).T = P.T) (Y : ℝ → ℝ → (R4 →L[ℝ] R4))
    (hY : ∀ ε, IsLinearizedFlow (fun y => H y + ε * g y) (Ps ε).x (Y ε)) :
    {ε : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      (linearizedXiPath (fun y => H y + ε * g y) (Ps ε) (Y ε) 1 ^ n).mulVec v = v}.Countable := by
  have hH := hS.1
  have hSp : ∀ t, 0 < fderiv ℝ H (P.x t) (P.x t) := fun t => hS.2.2 _ (P.trajectory.2 t)
  have hmin : ∀ t, IsLocalMin g (P.x t) := fun t =>
    Eventually.of_forall fun y => by rw [hgP t]; exact hg0 y
  have hg1 : ∀ t, fderiv ℝ g (P.x t) = 0 := fun t => (hmin t).fderiv_eq_zero
  have hxc := (trajectory_contDiff hH P.trajectory).continuous
  have hsm : ∀ ε : ℝ, ContDiff ℝ ∞ (fun y => H y + ε * g y) := fun ε =>
    hH.add (contDiff_const.mul hg)
  have hd1 : ∀ ε t, fderiv ℝ (fun y => H y + ε * g y) (P.x t) = fderiv ℝ H (P.x t) := fun ε t => by
    have := ((hH.differentiable (by simp) (P.x t)).hasFDerivAt.add
      ((hg.differentiable (by simp) (P.x t)).hasFDerivAt.const_mul ε)).fderiv
    rw [hg1 t, smul_zero, add_zero] at this
    exact this
  refine Matrix.countable_pow_mulVec_eq_self
    (fun ε => linearizedXiPath (fun y => H y + ε * g y) (Ps ε) (Y ε) 1) _ (fun ε => ?_) (fun ε => ?_)
    (fun ε i j => hasDerivAt_linearizedXiPath_add_smul H g hH hg P hSp hg1 Ps hx hT Y hY ε i j)
  · exact (linearizedXiPath_isSymplecticPath_of_isOpen (fun y => H y + ε * g y) univ isOpen_univ
      (hsm ε).contDiffOn (Ps ε) (fun _ => mem_univ _)
      (fun t => by rw [hx, hd1]; exact hSp t) (Y ε) (hY ε)).2.1 1 ⟨zero_le_one, le_rfl⟩
  · set Z : Fin 2 → R4 := ![xiFrame1 H (P.x 0), xiFrame2 H (P.x 0)] with hZ
    have hYc : ∀ u, Continuous fun t => Y ε t u := fun u =>
      ((linearizedFlow_contDiff (hsm ε) (Ps ε).trajectory (hY ε)).continuous).clm_apply
        continuous_const
    have hc : ∀ u w, Continuous fun t => fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t u) (Y ε t w) :=
      fun u w => (((contDiff_fderiv2_of_smooth hg).continuous.comp hxc).clm_apply
        (hYc u)).clm_apply (hYc w)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact intervalIntegral.integral_congr fun t _ => D2_symm hg _ _ _
    · set u : R4 := v 0 • Z 0 + v 1 • Z 1 with hu
      have hq : star v ⬝ᵥ (Matrix.of fun i j => ∫ t in (0 : ℝ)..P.T,
          fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t (Z i)) (Y ε t (Z j))).mulVec v =
          ∫ t in (0 : ℝ)..P.T, fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t u) (Y ε t u) := by
        have hi : ∀ i j, IntervalIntegrable (fun t => fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t (Z i))
            (Y ε t (Z j))) MeasureTheory.volume 0 P.T := fun i j => (hc _ _).intervalIntegrable _ _
        have e : ∀ t, fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t u) (Y ε t u) =
            (v 0 * v 0 * fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t (Z 0)) (Y ε t (Z 0)) +
              v 0 * v 1 * fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t (Z 0)) (Y ε t (Z 1))) +
            (v 1 * v 0 * fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t (Z 1)) (Y ε t (Z 0)) +
              v 1 * v 1 * fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t (Z 1)) (Y ε t (Z 1))) := fun t => by
          simp only [hu, map_add, map_smul, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
          ring
        simp only [e]
        rw [intervalIntegral.integral_add (((hi 0 0).const_mul _).add ((hi 0 1).const_mul _))
            (((hi 1 0).const_mul _).add ((hi 1 1).const_mul _)),
          intervalIntegral.integral_add ((hi 0 0).const_mul _) ((hi 0 1).const_mul _),
          intervalIntegral.integral_add ((hi 1 0).const_mul _) ((hi 1 1).const_mul _)]
        simp only [intervalIntegral.integral_const_mul]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Pi.star_apply,
          star_trivial]
        ring
      rw [hq]
      have hnn : ∀ t, 0 ≤ fderiv ℝ (fderiv ℝ g) (P.x t) (Y ε t u) (Y ε t u) := fun t =>
        IsLocalMin.fderiv_fderiv_apply_self_nonneg (hg.of_le (WithTop.coe_le_coe.2 le_top)) (hmin t) _
      have h0 : 0 < fderiv ℝ (fderiv ℝ g) (P.x 0) (Y ε 0 u) (Y ε 0 u) := by
        refine hpos _ fun hm => hv ?_
        rw [(hY ε).1, ContinuousLinearMap.id_apply] at hm
        obtain ⟨c, hcX⟩ := Submodule.mem_span_singleton.1 hm
        have h12 : omega0 (Z 0) (Z 1) = 1 := omega0_xiFrame12 (hSp 0)
        have h1 : omega0 (Z 0) (hamiltonianVectorField H (P.x 0)) = 0 :=
          omega0_xiFrame_X (hSp 0) quatQ2
        have h2 : omega0 (Z 1) (hamiltonianVectorField H (P.x 0)) = 0 :=
          omega0_xiFrame_X (hSp 0) quatQ1
        have e2 : ∀ (X W : R4) (c : ℝ), omega0 W (c • X) = c * omega0 W X := by
          intros; simp [omega0]; ring
        have a1 : v 1 = 0 := by
          have h3 : omega0 (Z 0) u = v 1 := by
            rw [omega0_antisymm, hu, omega0_lin_left, omega0_self, omega0_antisymm (Z 1), h12]; ring
          rw [← h3, ← hcX, e2, h1, mul_zero]
        have a0 : v 0 = 0 := by
          have h3 : omega0 (Z 1) u = -v 0 := by
            rw [omega0_antisymm, hu, omega0_lin_left, omega0_self, h12]; ring
          rw [← hcX, e2, h2, mul_zero] at h3
          linarith
        ext i; fin_cases i <;> assumption
      exact intervalIntegral.integral_pos P.T_pos (hc u u).continuousOn (fun t _ => hnn t)
        ⟨0, ⟨le_rfl, P.T_pos.le⟩, h0⟩

private theorem exists_approx_nondegenerate_along_orbits_aux (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P Q : PeriodicOrbit H) :
    ∃ Hs : ℕ → R4 → ℝ, (∀ k, IsStrictlyStarShapedLevel (Hs k)) ∧
      (∀ k (R : PeriodicOrbit (Hs k)), R.image ⊆ P.image ∪ Q.image →
      ∀ (Y : ℝ → (R4 →L[ℝ] R4)), IsLinearizedFlow (Hs k) R.x Y →
      ∀ v : Fin 2 → ℝ, (linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0) ∧
      (∀ k, ∀ y ∈ P.image ∪ Q.image, Hs k y = H y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H y) ∧
      (∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H)
        Filter.atTop K) := by
  have hH := hS.1
  obtain ⟨P₀, hP₀, hPx, -⟩ := exists_prime_periodicOrbit_cover H hS P
  obtain ⟨Q₀, hQ₀, hQx, -⟩ := exists_prime_periodicOrbit_cover H hS Q
  have hPi : P₀.image = P.image := by rw [PeriodicOrbit.image, hPx]; rfl
  have hQi : Q₀.image = Q.image := by rw [PeriodicOrbit.image, hQx]; rfl
  obtain ⟨g₁, a1, a2, a3, a4, a5⟩ := ndg_bump hS P₀ Q₀ hP₀
  obtain ⟨g₂, b1, b2, b3, b4, b5⟩ := ndg_bump hS Q₀ P₀ hQ₀
  rw [hPi, hQi] at a4
  rw [hPi, hQi, union_comm] at b4
  set g : R4 → ℝ := fun y => g₁ y + g₂ y with hgdef
  have hg : ContDiff ℝ ∞ g := a1.add b1
  have hgs : HasCompactSupport g := a2.add b2
  have hg0 : ∀ y, 0 ≤ g y := fun y => add_nonneg (a3 y) (b3 y)
  have hgz : ∀ y ∈ P.image ∪ Q.image, g y = 0 := fun y hy => by
    simp only [hgdef]; rw [a4 y hy, b4 y hy, add_zero]
  have hD2 : ∀ y v, fderiv ℝ (fderiv ℝ g) y v v =
      fderiv ℝ (fderiv ℝ g₁) y v v + fderiv ℝ (fderiv ℝ g₂) y v v := by
    intro y v
    have e : fderiv ℝ g = fun y => fderiv ℝ g₁ y + fderiv ℝ g₂ y := funext fun y =>
      ((a1.differentiable (by simp) y).hasFDerivAt.add
        (b1.differentiable (by simp) y).hasFDerivAt).fderiv
    rw [e]
    have := (((contDiff_fderiv_of_smooth a1).differentiable (by simp) y).hasFDerivAt.add
      ((contDiff_fderiv_of_smooth b1).differentiable (by simp) y).hasFDerivAt).fderiv
    exact congrArg (fun L => L v v) this
  have hnn : ∀ (f : R4 → ℝ), ContDiff ℝ ∞ f → (∀ y, 0 ≤ f y) → ∀ y, f y = 0 → ∀ v,
      0 ≤ fderiv ℝ (fderiv ℝ f) y v v := fun f hf h0 y hy v =>
    IsLocalMin.fderiv_fderiv_apply_self_nonneg (hf.of_le (WithTop.coe_le_coe.2 le_top))
      (Eventually.of_forall fun z => by rw [hy]; exact h0 z) v
  have hgd : ∀ y ∈ P.image ∪ Q.image, fderiv ℝ g y = 0 := fun y hy =>
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun z => by rw [hgz y hy]; exact hg0 z)
  set Hε : ℝ → R4 → ℝ := fun ε y => H y + ε * g y with hHε
  have hsm : ∀ ε, ContDiff ℝ ∞ (Hε ε) := fun ε => hH.add (contDiff_const.mul hg)
  have hjet : ∀ ε, ∀ y ∈ P.image ∪ Q.image, Hε ε y = H y ∧ fderiv ℝ (Hε ε) y = fderiv ℝ H y := by
    intro ε y hy
    refine ⟨by simp [hHε, hgz y hy], ?_⟩
    have := ((hH.differentiable (by simp) y).hasFDerivAt.add
      ((hg.differentiable (by simp) y).hasFDerivAt.const_mul ε)).fderiv
    rw [hgd y hy, smul_zero, add_zero] at this
    exact this
  have hPm : ∀ t, P₀.x t ∈ P.image ∪ Q.image := fun t => Or.inl (hPi ▸ mem_range_self t)
  have hQm : ∀ t, Q₀.x t ∈ P.image ∪ Q.image := fun t => Or.inr (hQi ▸ mem_range_self t)
  let Ps : ∀ ε, PeriodicOrbit (Hε ε) := fun ε => ndgLift P₀ fun t => hjet ε _ (hPm t)
  let Qs : ∀ ε, PeriodicOrbit (Hε ε) := fun ε => ndgLift Q₀ fun t => hjet ε _ (hQm t)
  choose YP hYP using fun ε => ndg_exists_flow (hsm ε) (Ps ε)
  choose YQ hYQ using fun ε => ndg_exists_flow (hsm ε) (Qs ε)
  have cP := ndg_countable hS hg hg0 P₀ (fun t => hgz _ (hPm t))
    (fun v hv => by
      rw [hD2]
      exact add_pos_of_pos_of_nonneg (a5 v hv) (hnn g₂ b1 b3 _ (b4 _ (hPm 0)) v))
    Ps (fun _ => rfl) (fun _ => rfl) YP hYP
  have cQ := ndg_countable hS hg hg0 Q₀ (fun t => hgz _ (hQm t))
    (fun v hv => by
      rw [hD2]
      exact add_pos_of_nonneg_of_pos (hnn g₁ a1 a3 _ (a4 _ (hQm 0)) v) (b5 v hv))
    Qs (fun _ => rfl) (fun _ => rfl) YQ hYQ
  -- small admissible parameters outside the countable bad set
  have hstar := StarShapedLevel.eventually_add_smul (hH.of_le (WithTop.coe_le_coe.2 le_top))
    (hg.of_le (WithTop.coe_le_coe.2 le_top)) hgs hS.2.1 hS.2.2
  obtain ⟨δ, hδ, hstar⟩ := Metric.eventually_nhds_iff.1 hstar
  have hpick : ∀ k : ℕ, ∃ ε : ℝ, ε ∈ Ioo 0 (min δ (1 / ((k : ℝ) + 1))) ∧ ε ∉ _ := fun k => by
    have hm : 0 < min δ (1 / ((k : ℝ) + 1)) := lt_min hδ (by positivity)
    obtain ⟨ε, h1, h2⟩ := ((cP.union cQ).dense_compl ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 hm)
    exact ⟨ε, h2, h1⟩
  choose e he hbad using hpick
  have he0 : Tendsto e atTop (𝓝 0) :=
    squeeze_zero (fun k => (he k).1.le) (fun k => ((he k).2.trans_le (min_le_right _ _)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hSk : ∀ k, IsStrictlyStarShapedLevel (Hε (e k)) := fun k => by
    have h := hstar (y := e k) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (he k).1]
      exact (he k).2.trans_le (min_le_left _ _))
    exact ⟨hsm _, h.1, h.2⟩
  refine ⟨fun k => Hε (e k), hSk, fun k R hR Y hY v hv => ?_, fun k => hjet (e k), fun m K hK => ?_⟩
  · have hb := hbad k
    rw [mem_union, not_or] at hb
    rcases hR (mem_range_self 0) with h | h
    · refine linearizedXiPath_eq_zero_of_mulVec_eq (Hε (e k)) (hSk k) (Ps (e k)) hP₀ (YP (e k))
        (hYP (e k)) (fun n hn w hw => ?_) R (by change R.x 0 ∈ P₀.image; rw [hPi]; exact h) Y hY v hv
      by_contra hw0
      exact hb.1 ⟨n, hn, w, hw0, hw⟩
    · refine linearizedXiPath_eq_zero_of_mulVec_eq (Hε (e k)) (hSk k) (Qs (e k)) hQ₀ (YQ (e k))
        (hYQ (e k)) (fun n hn w hw => ?_) R (by change R.x 0 ∈ Q₀.image; rw [hQi]; exact h) Y hY v hv
      by_contra hw0
      exact hb.2 ⟨n, hn, w, hw0, hw⟩
  · have hgm : Continuous (iteratedFDeriv ℝ m g) :=
      hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hgm.continuousOn
    have hit : ∀ ε y, iteratedFDeriv ℝ m (Hε ε) y =
        iteratedFDeriv ℝ m H y + ε • iteratedFDeriv ℝ m g y := fun ε y => by
      have h1 : ContDiffAt ℝ m H y := (hH.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      have h2 : ContDiffAt ℝ m g y := (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      have e1 : Hε ε = H + ε • g := by funext z; simp [hHε]
      rw [e1, iteratedFDeriv_add_apply (f := H) (g := ε • g) h1 (h2.const_smul ε),
        iteratedFDeriv_const_smul_apply h2]
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hlim : Tendsto (fun k => |e k| * |C|) atTop (𝓝 0) := by
      simpa using (he0.abs).mul_const |C|
    filter_upwards [hlim.eventually (gt_mem_nhds hη)] with k hk y hy
    rw [hit, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((hC y hy).trans (le_abs_self C)) (abs_nonneg _)).trans_lt hk

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) (P Q : PeriodicOrbit H) :
    ∃ Hs : ℕ → R4 → ℝ, (∀ k, IsStrictlyStarShapedLevel (Hs k)) ∧
      (∀ k (R : PeriodicOrbit (Hs k)), R.image ⊆ P.image ∪ Q.image →
      ∀ (Y : ℝ → (R4 →L[ℝ] R4)), IsLinearizedFlow (Hs k) R.x Y →
      ∀ v : Fin 2 → ℝ, (linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0) ∧
      (∀ k, ∀ y ∈ P.image ∪ Q.image, Hs k y = H y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H y) ∧
      (∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) Filter.atTop K) :=
  exists_approx_nondegenerate_along_orbits_aux H hS P Q

end

open HryniewiczCriterion

theorem HryniewiczCriterion.exists_approx_nondegenerate_along_orbits (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) (P Q : PeriodicOrbit H) :
    ∃ Hs : ℕ → R4 → ℝ, (∀ k, IsStrictlyStarShapedLevel (Hs k)) ∧
      (∀ k (R : PeriodicOrbit (Hs k)), R.image ⊆ P.image ∪ Q.image →
      ∀ (Y : ℝ → (R4 →L[ℝ] R4)), IsLinearizedFlow (Hs k) R.x Y →
      ∀ v : Fin 2 → ℝ, (linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0) ∧
      (∀ k, ∀ y ∈ P.image ∪ Q.image, Hs k y = H y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H y) ∧
      (∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) Filter.atTop K) := by
  first
  | exact _root_.solution H hS P Q
  | (apply _root_.solution <;> assumption)
