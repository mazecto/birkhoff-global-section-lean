import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Theorems.Thm_AsymptoticOperator_linearODE_existsUnique
import Theorems.Thm_HryniewiczCriterion_exists_mulVec_eq_iff
import Theorems.Thm_HryniewiczCriterion_exists_parametric_hamiltonianFlow
import Theorems.Thm_HryniewiczCriterion_trajectory_not_mem_image_of_start
import Theorems.Thm_HryniewiczCriterion_linearizedFlow_solution_eq
import Theorems.Thm_Function_Periodic_exists_contDiff_integral_fderiv_pos
import Theorems.Thm_HryniewiczCriterion_exists_hamiltonianFlow
import Theorems.Thm_HryniewiczCriterion_exists_pos_forall_le_period

section


open Filter Topology Set MeasureTheory
open scoped ContDiff
open scoped ContDiff NNReal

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

variable {H : R4 → ℝ}

private theorem ku_xT (P : PeriodicOrbit H) : P.x P.T = P.x 0 := by
  have := P.periodic 0; rwa [zero_add] at this

private theorem ku_exists_flow (hH : ContDiff ℝ ∞ H) {x : ℝ → R4} (hx : IsTrajectory H x) :
    ∃ Y, IsLinearizedFlow H x Y ∧ ∀ Y', IsLinearizedFlow H x Y' → Y' = Y := by
  have hB : Continuous fun t => ContinuousLinearMap.compL ℝ R4 R4 R4
      (fderiv ℝ (hamiltonianVectorField H) (x t)) := by
    refine (ContinuousLinearMap.continuous _).comp ?_
    exact ((contDiff_hvf hH).continuous_fderiv (by simp)).comp (trajectory_contDiff hH hx).continuous
  obtain ⟨Y, hY, hu⟩ := AsymptoticOperator.linearODE_existsUnique _ hB (ContinuousLinearMap.id ℝ R4)
  exact ⟨Y, ⟨hY.1, hY.2⟩, fun Y' h => hu Y' ⟨h.1, h.2⟩⟩

private theorem ku_X_ne {y : R4} (hy : 0 < fderiv ℝ H y y) : hamiltonianVectorField H y ≠ 0 := by
  intro h0
  have h := omega0_y_X (H := H) y
  rw [h0] at h
  have : omega0 y 0 = 0 := by simp [omega0]
  linarith

/-- the same orbit for a Hamiltonian with the same `1`-jet along it -/
private def kuLift {H' : R4 → ℝ} (R : PeriodicOrbit H)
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

end HryniewiczCriterion

namespace HryniewiczCriterion

variable {H : R4 → ℝ}

/-- a non-degenerate orbit: tangent vectors fixed modulo `X_H` are multiples of `X_H` -/
private theorem ku_crit1 (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H P.x Y)
    (hnd : ∀ v : Fin 2 → ℝ, (linearizedXiPath H P Y 1).mulVec v = v → v = 0)
    {w : R4} (hw : fderiv ℝ H (P.x 0) w = 0) {c : ℝ}
    (h : Y P.T w = w + c • hamiltonianVectorField H (P.x 0)) :
    ∃ e : ℝ, w = e • hamiltonianVectorField H (P.x 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨v, h1, h2⟩ := (exists_mulVec_eq_iff H hS P Y hY).2 ⟨w, c, hw, h, hc⟩
  exact h1 (hnd v h2)

/-- a degenerate orbit has a tangent vector fixed modulo `X_H` that is not a multiple of `X_H` -/
private theorem ku_crit2 (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H P.x Y)
    {v : Fin 2 → ℝ} (hv0 : v ≠ 0) (hv : (linearizedXiPath H P Y 1).mulVec v = v) :
    ∃ (w : R4) (c : ℝ), fderiv ℝ H (P.x 0) w = 0 ∧
      Y P.T w = w + c • hamiltonianVectorField H (P.x 0) ∧
      ∀ e : ℝ, w ≠ e • hamiltonianVectorField H (P.x 0) :=
  (exists_mulVec_eq_iff H hS P Y hY).1 ⟨v, hv0, hv⟩

/-- degenerate periodic orbit -/
private def KUDeg (H : R4 → ℝ) (R : PeriodicOrbit H) : Prop :=
  ∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H R.x Y ∧
    v ≠ 0 ∧ (linearizedXiPath H R Y 1).mulVec v = v

end HryniewiczCriterion

namespace HryniewiczCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- data of a flow of a family -/
private structure KUFlow (G : E → R4 → ℝ) (Φ : E → ℝ → R4 → R4) : Prop where
  smooth : ContDiff ℝ ∞ (fun q : E × ℝ × R4 => Φ q.1 q.2.1 q.2.2)
  group : ∀ ε s t x, Φ ε s (Φ ε t x) = Φ ε (s + t) x
  flow : ∀ ε : E, ‖ε‖ < 1 → ∀ y : ℝ → R4, IsTrajectory (G ε) y → ∀ s t, Φ ε s (y t) = y (t + s)
  lin : ∀ ε : E, ‖ε‖ < 1 → ∀ y : ℝ → R4, IsTrajectory (G ε) y →
    IsLinearizedFlow (G ε) y (fun t => fderiv ℝ (Φ ε t) (y 0))
  var0 : ∀ ε : E, ‖ε‖ < 1 → ∀ y : ℝ → R4, IsTrajectory (G ε) y → ∀ (e : E) (v : R4),
    fderiv ℝ (fun q : E × R4 => Φ q.1 0 q.2) (ε, y 0) (e, v) = v
  var : ∀ ε : E, ‖ε‖ < 1 → ∀ y : ℝ → R4, IsTrajectory (G ε) y → ∀ (e : E) (v : R4) t,
    HasDerivAt (fun t => fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))
      (fderiv ℝ (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) (ε, y t)
        (e, fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))) t

private theorem ku_exists_KUFlow [FiniteDimensional ℝ E] (G : E → R4 → ℝ)
    (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2)
    (r : ℝ) (hr : ∀ ε y, G ε y = 1 → ‖y‖ < r) : ∃ Φ, KUFlow G Φ := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_parametric_hamiltonianFlow G hG r hr
  exact ⟨Φ, h1, h2, fun ε hε y hy => (h3 ε hε y hy).1, fun ε hε y hy => (h3 ε hε y hy).2.1,
    fun ε hε y hy e v => ((h3 ε hε y hy).2.2 e v).1, fun ε hε y hy e v => ((h3 ε hε y hy).2.2 e v).2⟩

variable {G : E → R4 → ℝ} {Φ : E → ℝ → R4 → R4}

private theorem KUFlow.smooth_t (h : KUFlow G Φ) (t : ℝ) :
    ContDiff ℝ ∞ (fun q : E × R4 => Φ q.1 t q.2) :=
  h.smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

private theorem KUFlow.smooth_x (h : KUFlow G Φ) (ε : E) (t : ℝ) : ContDiff ℝ ∞ (Φ ε t) :=
  (h.smooth_t t).comp (contDiff_const.prodMk contDiff_id)

/-- the differential of the flow in all variables -/
private theorem KUFlow.fderiv_all (h : KUFlow G Φ) {ε : E} (hε : ‖ε‖ < 1) {y : ℝ → R4}
    (hy : IsTrajectory (G ε) y) (T : ℝ) (e : E) (τ : ℝ) (w : R4) :
    fderiv ℝ (fun q : E × ℝ × R4 => Φ q.1 q.2.1 q.2.2) (ε, T, y 0) (e, τ, w) =
      τ • hamiltonianVectorField (G ε) (y T) +
        fderiv ℝ (fun q : E × R4 => Φ q.1 T q.2) (ε, y 0) (e, w) := by
  have hd := (h.smooth.differentiable (by simp) (ε, T, y 0)).hasFDerivAt
  have e1 : ((e, τ, w) : E × ℝ × R4) = (0, τ, 0) + (e, 0, w) := by simp
  rw [e1, map_add]
  congr 1
  · have h1 : HasDerivAt (fun t : ℝ => ((ε, t, y 0) : E × ℝ × R4)) (0, 1, 0) T :=
      (hasDerivAt_const T ε).prodMk ((hasDerivAt_id T).prodMk (hasDerivAt_const T (y 0)))
    have h2 := hd.comp_hasDerivAt T h1
    have h3 : HasDerivAt (fun t => Φ ε t (y 0)) (hamiltonianVectorField (G ε) (y T)) T := by
      have : (fun t => Φ ε t (y 0)) = y := funext fun t => by simpa using h.flow ε hε y hy t 0
      rw [this]; exact hy.1 T
    have h4 := h2.unique h3
    have e2 : ((0 : E), τ, (0 : R4)) = τ • ((0 : E), (1 : ℝ), (0 : R4)) := by simp
    rw [e2, map_smul, h4]
  · have h1 : HasFDerivAt (fun q : E × R4 => ((q.1, T, q.2) : E × ℝ × R4))
        ((ContinuousLinearMap.fst ℝ E R4).prod
          ((0 : E × R4 →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ E R4))) (ε, y 0) :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_const T _).prodMk hasFDerivAt_snd)
    have h2 := (HasFDerivAt.comp (ε, y 0) (g := fun q : E × ℝ × R4 => Φ q.1 q.2.1 q.2.2) hd h1).fderiv
    have h3 : fderiv ℝ (fun q : E × R4 => Φ q.1 T q.2) (ε, y 0) = _ := h2
    rw [h3]; rfl

private theorem KUFlow.fderiv_zero (h : KUFlow G Φ) (ε : E) (T : ℝ) (x w : R4) :
    fderiv ℝ (fun q : E × R4 => Φ q.1 T q.2) (ε, x) (0, w) = fderiv ℝ (Φ ε T) x w := by
  have h1 := ((h.smooth_t T).differentiable (by simp) (ε, x)).hasFDerivAt
  have h2 := (HasFDerivAt.comp (g := fun q : E × R4 => Φ q.1 T q.2) x h1
    (hasFDerivAt_prodMk_right ε x)).fderiv
  have h3 : fderiv ℝ (Φ ε T) x = _ := h2
  rw [h3]; rfl

/-- the flow carries `X` to itself -/
private theorem KUFlow.map_X (h : KUFlow G Φ) {ε : E} (hε : ‖ε‖ < 1) {y : ℝ → R4}
    (hy : IsTrajectory (G ε) y) (T : ℝ) :
    fderiv ℝ (Φ ε T) (y 0) (hamiltonianVectorField (G ε) (y 0)) =
      hamiltonianVectorField (G ε) (y T) := by
  have h1 := ((h.smooth_x ε T).differentiable (by simp) (y 0)).hasFDerivAt.comp_hasDerivAt 0 (hy.1 0)
  have e : (Φ ε T ∘ y) = fun t => y (t + T) := funext fun t => h.flow ε hε y hy T t
  rw [e] at h1
  have h2 : HasDerivAt (fun t => y (t + T)) (hamiltonianVectorField (G ε) (y (0 + T))) 0 :=
    (hy.1 (0 + T)).comp_add_const 0 T
  rw [zero_add] at h2
  exact h1.unique h2

private theorem ku_shift_traj {H : R4 → ℝ} {y : ℝ → R4} (hy : IsTrajectory H y) (s : ℝ) :
    IsTrajectory H (fun t => y (t + s)) :=
  ⟨fun t => (hy.1 (t + s)).comp_add_const t s, fun _ => hy.2 _⟩

private theorem ku_mem_image {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) (P : PeriodicOrbit H) {y : ℝ → R4}
    (hy : IsTrajectory H y) {s : ℝ} (hs : y s ∈ P.image) (t : ℝ) : y t ∈ P.image := by
  by_contra hc
  refine trajectory_not_mem_image_of_start H hH P _ (ku_shift_traj hy t) (by simpa using hc) (s - t) ?_
  simpa using hs

private theorem ku_image_eq {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) (P R : PeriodicOrbit H)
    (h : R.x 0 ∈ P.image) : R.image = P.image := by
  refine Subset.antisymm (range_subset_iff.2 fun t => ku_mem_image hH P R.trajectory h t)
    (range_subset_iff.2 fun t => ?_)
  obtain ⟨s, hs⟩ := h
  exact ku_mem_image hH R P.trajectory (s := s) ⟨0, hs.symm⟩ t

private theorem dot4_add_smul (a b c : R4) (p q : ℝ) : dot4 (p • a + q • b) c = p * dot4 a c + q * dot4 b c := by
  simp [dot4, Fin.sum_univ_four]; ring

/-- pairing with a fixed vector -/
private noncomputable def kuL (X : R4) : R4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => dot4 y X
      map_add' := fun a b => by simpa using dot4_add_smul a b X 1 1
      map_smul' := fun c a => by simpa using dot4_add_smul a 0 X c 0 }

private theorem kuL_apply (X y : R4) : kuL X y = dot4 y X := rfl

/-- a transverse zero persists -/
private theorem ku_section {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ → ℝ}
    (hf : Continuous fun q : Z × ℝ => f q.1 q.2) {z₀ : Z} (h0 : f z₀ 0 = 0) {c : ℝ} (hc : 0 < c)
    (hd : HasDerivAt (f z₀) c 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 z₀, ∃ t, |t| < δ ∧ f z t = 0 := by
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (f z₀) 0 t :=
    (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hc)
  obtain ⟨b, hb, hb1⟩ := ((hs.filter_mono (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi (0 : ℝ)) =>
    ne_of_gt hs)).and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨a, ha, ha1⟩ := ((hs.filter_mono (nhdsWithin_mono 0 fun s (hs : s ∈ Iio (0 : ℝ)) =>
    ne_of_lt hs)).and (Ioo_mem_nhdsLT (neg_lt_zero.2 hδ))).exists
  rw [slope_def_field, h0, sub_zero, sub_zero] at ha hb
  have hb2 : 0 < f z₀ b := (div_pos_iff_of_pos_right hb1.1).1 hb
  have ha2 : f z₀ a < 0 := by
    by_contra hcc
    exact absurd (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hcc) ha1.2.le) (not_le.2 ha)
  have cb : Continuous fun z => f z b := hf.comp (continuous_id.prodMk continuous_const)
  have ca : Continuous fun z => f z a := hf.comp (continuous_id.prodMk continuous_const)
  filter_upwards [cb.continuousAt.eventually (lt_mem_nhds hb2),
    ca.continuousAt.eventually (gt_mem_nhds ha2)] with z h1 h2
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (ha1.2.trans hb1.1).le
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    (⟨h2.le, h1.le⟩ : (0 : ℝ) ∈ Icc (f z a) (f z b))
  exact ⟨t, abs_lt.2 ⟨by linarith [ha1.1, ht.1], by linarith [hb1.2, ht.2]⟩, ht0⟩

private theorem ku_choose_small {P : ℕ → ℝ → Prop} (h : ∀ δ > 0, ∀ᶠ k in atTop, ∃ t, |t| < δ ∧ P k t) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ᶠ k in atTop, P k (t k) := by
  have : ∀ k, ∃ t : ℝ, (∃ s, P k s) → P k t ∧ |t| < sInf ((fun s => |s|) '' {s | P k s}) + 1 / ((k : ℝ) + 1) := by
    intro k
    by_cases hk : ∃ s, P k s
    · obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := exists_lt_of_csInf_lt (s := (fun s : ℝ => |s|) '' {s | P k s})
        (Set.Nonempty.image _ hk) (lt_add_of_pos_right _ (by positivity : 0 < 1 / ((k : ℝ) + 1)))
      exact ⟨t, fun _ => ⟨ht, h2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose t ht using this
  refine ⟨t, ?_, (h 1 one_pos).mono fun k ⟨s, _, hs⟩ => (ht k ⟨s, hs⟩).1⟩
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have h1 := (h (δ / 2) (half_pos hδ)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨⟨s, hs, hPs⟩, h2⟩ := hN k hk.le
  have h3 := (ht k ⟨s, hPs⟩).2
  have h4 : sInf ((fun s : ℝ => |s|) '' {s | P k s}) ≤ |s| :=
    csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact abs_nonneg u⟩ ⟨s, hPs, rfl⟩
  rw [Real.dist_eq, sub_zero]; linarith

private theorem ku_dot_pos {X : R4} (hX : X ≠ 0) : 0 < dot4 X X := dot4_pos hX


/-- sequences of points moved to a transverse hyperplane through `P.x 0` -/
private theorem ku_to_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → R4 → ℝ} {Φ : E → ℝ → R4 → R4} (hΦ : KUFlow G Φ) (hS : IsStrictlyStarShapedLevel (G 0))
    {y : ℝ → R4} (hy : IsTrajectory (G 0) y) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : E × R4 in 𝓝 (0, y 0), ∃ t, |t| < δ ∧
      dot4 (Φ z.1 t z.2) (hamiltonianVectorField (G 0) (y 0)) =
        dot4 (y 0) (hamiltonianVectorField (G 0) (y 0)) := by
  set X := hamiltonianVectorField (G 0) (y 0) with hX
  have hX0 : X ≠ 0 := ku_X_ne (hS.2.2 _ (hy.2 0))
  have h0 : ∀ t, Φ 0 t (y 0) = y t := fun t => by
    simpa using hΦ.flow 0 (by simp) y hy t 0
  have hf : Continuous fun q : (E × R4) × ℝ => kuL X (Φ q.1.1 q.2 q.1.2) - kuL X (y 0) :=
    ((kuL X).continuous.comp (hΦ.smooth.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))).sub continuous_const
  have hd : HasDerivAt (fun t => kuL X (Φ 0 t (y 0)) - kuL X (y 0)) (dot4 X X) 0 := by
    simp_rw [h0]
    exact ((kuL X).hasFDerivAt.comp_hasDerivAt 0 (hy.1 0)).sub_const _
  have := ku_section (Z := E × R4) (z₀ := (0, y 0))
    (f := fun z t => kuL X (Φ z.1 t z.2) - kuL X (y 0)) hf (by simp [h0]) (ku_dot_pos hX0) hd hδ
  filter_upwards [this] with z ⟨t, ht, h1⟩
  exact ⟨t, ht, sub_eq_zero.1 h1⟩

end HryniewiczCriterion

namespace HryniewiczCriterion

private theorem ku_omega_zero {u : R4} (hu : ∀ w, omega0 u w = 0) : u = 0 := by
  ext i
  fin_cases i
  · simpa [omega0] using hu (Pi.single 1 1)
  · simpa [omega0] using hu (Pi.single 0 1)
  · simpa [omega0] using hu (Pi.single 3 1)
  · simpa [omega0] using hu (Pi.single 2 1)

private theorem ku_lin_inj {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) {x : ℝ → R4} {Y : ℝ → (R4 →L[ℝ] R4)}
    (hY : IsLinearizedFlow H x Y) (t : ℝ) {a b : R4} (h : Y t a = Y t b) : a = b := by
  refine sub_eq_zero.1 (ku_omega_zero fun w => ?_)
  rw [← omega0_linearizedFlow hH hY _ _ t, map_sub, h, sub_self]; simp [omega0]

private theorem ku_lin_X {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) {x : ℝ → R4} (hx : IsTrajectory H x)
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H x Y) (t : ℝ) :
    Y t (hamiltonianVectorField H (x 0)) = hamiltonianVectorField H (x t) :=
  (linearizedFlow_solution_eq H univ isOpen_univ hH.contDiffOn x (fun _ => mem_univ _) Y hY
    (fun t => hamiltonianVectorField H (x t)) (fun t => HasFDerivAt.comp_hasDerivAt t
      ((contDiff_hvf hH).differentiable (by simp) (x t)).hasFDerivAt (hx.1 t)) t).symm

/-- times at which a prime orbit returns to a point -/
private theorem ku_prime_inj {H : R4 → ℝ} (P : PeriodicOrbit H) (hP : P.IsPrime)
    {Φ : ℝ → R4 → R4} (hΦ : ∀ s t, Φ s (P.x t) = P.x (t + s)) (t₀ t : ℝ) (h : P.x t = P.x t₀) :
    ∃ k : ℤ, t = t₀ + k * P.T := by
  have hper : Function.Periodic P.x P.T := P.periodic
  have h1 : P.x (t - t₀) = P.x 0 := by
    have := congrArg (Φ (-t₀)) h
    rw [hΦ, hΦ] at this
    simpa [sub_eq_add_neg] using this
  refine ⟨toIcoDiv P.T_pos 0 (t - t₀), ?_⟩
  have h2 := toIcoMod_mem_Ico P.T_pos 0 (t - t₀)
  have h3 : toIcoMod P.T_pos 0 (t - t₀) = t - t₀ - toIcoDiv P.T_pos 0 (t - t₀) * P.T := by
    rw [toIcoMod, zsmul_eq_mul]
  by_contra hc
  have h4 : P.x (toIcoMod P.T_pos 0 (t - t₀)) = P.x 0 := by rw [h3, hper.sub_int_mul_eq, h1]
  have h5 : toIcoMod P.T_pos 0 (t - t₀) ≠ 0 := fun h => hc (by rw [h] at h3; linarith)
  exact hP _ (lt_of_le_of_ne h2.1 (Ne.symm h5)) (by simpa using h2.2) h4

end HryniewiczCriterion

namespace HryniewiczCriterion

private theorem ku_cont_dot : Continuous fun q : R4 × R4 => dot4 q.1 q.2 := by
  unfold dot4; fun_prop

/-- a perturbation function detecting one tangent direction -/
private theorem ku_detect {H : R4 → ℝ} (hS : IsStrictlyStarShapedLevel H) {r : ℝ}
    (hr : ∀ y, H y = 1 → ‖y‖ < r) {K : Set R4} (hK : IsCompact K) (P : PeriodicOrbit H)
    (hP : P.IsPrime) (hPK : ∀ t, P.x t ∉ K) {Φ : ℝ → R4 → R4}
    (hΦ : ∀ s t, Φ s (P.x t) = P.x (t + s))
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H P.x Y) {v : R4}
    (hv : ∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) :
    ∃ g : R4 → ℝ, (ContDiff ℝ ∞ g ∧ (∀ y, r ≤ ‖y‖ → g y = 0) ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, g y = 0) ∧ g (P.x 0) = 0 ∧
      0 < ∫ t in (0 : ℝ)..P.T, fderiv ℝ g (P.x t) (Y t v) := by
  have hH := hS.1
  have hT := P.T_pos
  set t₀ := P.T / 2 with ht₀
  have hd : deriv P.x t₀ = hamiltonianVectorField H (P.x t₀) := (P.trajectory.1 t₀).deriv
  obtain ⟨η, hη, hdis⟩ := (Set.disjoint_singleton_left.2 (hPK t₀)).exists_cthickenings
    isCompact_singleton hK.isClosed
  obtain ⟨g, g1, -, g3, g4, g5⟩ := Function.Periodic.exists_contDiff_integral_fderiv_pos hT
    (trajectory_contDiff hH P.trajectory) P.periodic (t₀ := t₀) ⟨by positivity, by linarith⟩
    (fun t ht => ku_prime_inj P hP hΦ t₀ t ht)
    (by rw [hd]; exact ku_X_ne (hS.2.2 _ (P.trajectory.2 _)))
    (F := Metric.cthickening η K ∪ {y | r ≤ ‖y‖})
    (Metric.isClosed_cthickening.union (isClosed_le continuous_const continuous_norm))
    (by
      rintro (h | h)
      · exact Set.disjoint_left.1 hdis (Metric.self_subset_cthickening _ (mem_singleton _)) h
      · exact absurd (hr _ (P.trajectory.2 t₀)) (not_lt.2 h))
    (v := fun t => Y t v)
    ((linearizedFlow_contDiff hH P.trajectory hY).continuous.clm_apply continuous_const)
    (by
      rw [hd]
      intro h
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
      refine hv a (ku_lin_inj hH hY t₀ ?_)
      rw [map_smul, ku_lin_X hH P.trajectory hY, ha])
  exact ⟨g, ⟨g1, fun y hy => g4 y (Or.inr hy), Metric.thickening η K, Metric.isOpen_thickening,
    Metric.self_subset_thickening hη K, fun y hy =>
      g4 y (Or.inl (Metric.thickening_subset_cthickening _ _ hy))⟩, g3 0, g5⟩

/-- finitely many perturbation functions detecting all degenerate directions up to period `A` -/
private theorem ku_family {H : R4 → ℝ} (hS : IsStrictlyStarShapedLevel H) {r : ℝ}
    (hr : ∀ y, H y = 1 → ‖y‖ < r) {K : Set R4} (hK : IsCompact K) {A : ℝ}
    (hA : ∀ R : PeriodicOrbit H, R.T ≤ A → KUDeg H R → R.IsPrime ∧ ∀ t, R.x t ∉ K) :
    ∃ (n : ℕ) (g : Fin n → R4 → ℝ), (∀ i, ContDiff ℝ ∞ (g i) ∧ (∀ y, r ≤ ‖y‖ → g i y = 0) ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, g i y = 0) ∧
      ∀ (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)), P.T ≤ A → IsLinearizedFlow H P.x Y →
      ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      Y P.T v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (Y t v)) - β * g i (P.x 0) ≠ 0 := by
  have hH := hS.1
  obtain ⟨Φ, sΦ, hΦ1, hΦ2⟩ := exists_hamiltonianFlow H hS
  obtain ⟨a, ha, haP⟩ := exists_pos_forall_le_period H hS
  set X := hamiltonianVectorField H with hX
  have cX : Continuous X := (contDiff_hvf hH).continuous
  -- the joint differential
  let D : ℝ × R4 × R4 → R4 := fun q => fderiv ℝ (Φ q.1) q.2.1 q.2.2
  have cD : Continuous D := by
    have e : D = fun q => fderiv ℝ (fun p : ℝ × R4 => Φ p.1 p.2) (q.1, q.2.1) (0, q.2.2) := by
      funext q
      have h := (HasFDerivAt.comp (g := fun p : ℝ × R4 => Φ p.1 p.2) q.2.1
        (sΦ.differentiable (by simp) (q.1, q.2.1)).hasFDerivAt
        (hasFDerivAt_prodMk_right q.1 q.2.1)).fderiv
      have h' : fderiv ℝ (Φ q.1) q.2.1 = _ := h
      simp only [D]; rw [h']; rfl
    rw [e]
    exact ((sΦ.continuous_fderiv (by simp)).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).clm_apply
      (continuous_const.prodMk (continuous_snd.comp continuous_snd))
  -- the compact set of degenerate directions
  let Z : Set (R4 × ℝ × R4) := {z | H z.1 = 1 ∧ Φ z.2.1 z.1 = z.1 ∧ fderiv ℝ H z.1 z.2.2 = 0 ∧
    dot4 z.2.2 (X z.1) = 0 ∧ dot4 (X z.1) (X z.1) • (D (z.2.1, z.1, z.2.2) - z.2.2) =
      dot4 (D (z.2.1, z.1, z.2.2) - z.2.2) (X z.1) • X z.1}
  have c1 : Continuous fun z : R4 × ℝ × R4 => z.1 := continuous_fst
  have c2 : Continuous fun z : R4 × ℝ × R4 => z.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun z : R4 × ℝ × R4 => z.2.2 := continuous_snd.comp continuous_snd
  have cX1 : Continuous fun z : R4 × ℝ × R4 => X z.1 := cX.comp c1
  have cXX : Continuous fun z : R4 × ℝ × R4 => dot4 (X z.1) (X z.1) :=
    ku_cont_dot.comp (cX1.prodMk cX1)
  have cDz : Continuous fun z : R4 × ℝ × R4 => D (z.2.1, z.1, z.2.2) - z.2.2 :=
    (cD.comp (c2.prodMk (c1.prodMk c3))).sub c3
  have cDX : Continuous fun z : R4 × ℝ × R4 => dot4 (D (z.2.1, z.1, z.2.2) - z.2.2) (X z.1) :=
    ku_cont_dot.comp (cDz.prodMk cX1)
  have clZ : IsClosed Z := by
    refine (isClosed_eq (hH.continuous.comp c1) continuous_const).inter
      ((isClosed_eq (sΦ.continuous.comp (c2.prodMk c1)) c1).inter
      ((isClosed_eq (((contDiff_fderiv_of_smooth hH).continuous.comp c1).clm_apply c3)
        continuous_const).inter
      ((isClosed_eq (ku_cont_dot.comp (c3.prodMk cX1)) continuous_const).inter
      (isClosed_eq (cXX.smul cDz) (cDX.smul cX1)))))
  set C := Z ∩ (Metric.closedBall (0 : R4) r ×ˢ (Icc a A ×ˢ Metric.sphere (0 : R4) 1)) with hC
  have cC : IsCompact C := ((isCompact_closedBall _ _).prod (isCompact_Icc.prod
    (isCompact_sphere _ _))).inter_left clZ
  let good : (R4 → ℝ) → Prop := fun g => ContDiff ℝ ∞ g ∧ (∀ y, r ≤ ‖y‖ → g y = 0) ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, g y = 0
  let J : (R4 → ℝ) → R4 × ℝ × R4 → ℝ := fun g z =>
    dot4 (X z.1) (X z.1) * (∫ t in (0 : ℝ)..z.2.1, fderiv ℝ g (Φ t z.1) (D (t, z.1, z.2.2))) -
      dot4 (D (z.2.1, z.1, z.2.2) - z.2.2) (X z.1) * g z.1
  have cJ : ∀ g, ContDiff ℝ ∞ g → Continuous (J g) := by
    intro g hg
    have h1 : Continuous (Function.uncurry fun (z : R4 × ℝ × R4) (t : ℝ) =>
        fderiv ℝ g (Φ t z.1) (D (t, z.1, z.2.2))) :=
      ((contDiff_fderiv_of_smooth hg).continuous.comp (sΦ.continuous.comp
        (continuous_snd.prodMk (c1.comp continuous_fst)))).clm_apply
        (cD.comp (continuous_snd.prodMk ((c1.comp continuous_fst).prodMk (c3.comp continuous_fst))))
    exact (cXX.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h1 c2)).sub
      (cDX.mul (hg.continuous.comp c1))
  have hXpos : ∀ x, H x = 1 → 0 < dot4 (X x) (X x) := fun x hx =>
    ku_dot_pos (ku_X_ne (hS.2.2 x hx))
  -- detection at each point
  have hpt : ∀ z ∈ C, ∃ g, good g ∧ J g z ≠ 0 := by
    rintro ⟨x, T, v⟩ ⟨⟨h1, h2, h3, h4, h5⟩, -, ⟨hTa, hTA⟩, hv1⟩
    dsimp only at h1 h2 h3 h4 h5 hTa hTA hv1
    have htr : IsTrajectory H (fun t => Φ t x) := (hΦ1 x h1).2
    have hx0 : Φ 0 x = x := (hΦ1 x h1).1
    have hfl := (hΦ2 _ htr).1
    let P : PeriodicOrbit H := ⟨fun t => Φ t x, T, ha.trans_le hTa, htr, fun t => by
      have := hfl t T
      rw [h2] at this; change Φ (t + T) x = Φ t x; rw [this, add_comm]⟩
    have hY : IsLinearizedFlow H P.x fun t => fderiv ℝ (Φ t) x := by
      have := (hΦ2 _ htr).2; rwa [hx0] at this
    have hvX : ∀ e : ℝ, v ≠ e • X (P.x 0) := by
      intro e he
      have hP0 : P.x 0 = x := hx0
      rw [hP0] at he
      have h6 : dot4 (e • X x) (X x) = e * dot4 (X x) (X x) := by
        simpa using dot4_add_smul (X x) 0 (X x) e 0
      rw [he, h6] at h4
      have h7 : e = 0 := (mul_eq_zero.1 h4).resolve_right (hXpos x h1).ne'
      rw [h7, zero_smul] at he
      rw [he] at hv1; simp at hv1
    have hdeg : KUDeg H P := by
      by_contra hnd
      have hP0 : P.x 0 = x := hx0
      obtain ⟨e, he⟩ := ku_crit1 hS P hY (fun u hu => by
        by_contra hu0; exact hnd ⟨_, u, hY, hu0, hu⟩) (w := v) (by rw [hP0]; exact h3)
        (c := (dot4 (X x) (X x))⁻¹ * dot4 (D (T, x, v) - v) (X x)) (by
          rw [hP0]
          have h6 : D (T, x, v) - v = ((dot4 (X x) (X x))⁻¹ * dot4 (D (T, x, v) - v) (X x)) • X x := by
            rw [mul_smul, ← h5, smul_smul, inv_mul_cancel₀ (hXpos x h1).ne', one_smul]
          exact (sub_eq_iff_eq_add'.1 h6))
      exact hvX e he
    obtain ⟨hprime, hPK⟩ := hA P hTA hdeg
    obtain ⟨g, g1, g2, g3⟩ := ku_detect hS hr hK P hprime hPK hfl hY hvX
    refine ⟨g, g1, ?_⟩
    have g2' : g x = 0 := by rw [← hx0]; exact g2
    simp only [J, g2', mul_zero, sub_zero]
    exact (mul_pos (hXpos x h1) g3).ne'
  choose! g hg1 hg2 using hpt
  obtain ⟨s, hsC, hs⟩ := cC.elim_nhds_subcover (fun z => {z' | J (g z) z' ≠ 0}) fun z hz =>
    (cJ _ (hg1 z hz).1).continuousAt.eventually_ne (hg2 z hz)
  let en := s.equivFin
  refine ⟨s.card, fun i => g (en.symm i), fun i => hg1 _ (hsC _ (en.symm i).2), ?_⟩
  intro P Y hPA hY v β hv hvX hYv
  have hlin := (hΦ2 _ P.trajectory).2
  have hYe : ∀ t, Y t = fderiv ℝ (Φ t) (P.x 0) := by
    obtain ⟨Z, -, hu⟩ := ku_exists_flow hH P.trajectory
    intro t; rw [hu _ hY, ← hu _ hlin]
  have hfl : ∀ t, Φ t (P.x 0) = P.x t := fun t => by simpa using (hΦ2 _ P.trajectory).1 t 0
  set x := P.x 0 with hx
  have hx1 : H x = 1 := P.trajectory.2 0
  have hq := hXpos x hx1
  set c := dot4 v (X x) / dot4 (X x) (X x) with hc
  set v₁ := v - c • X x with hv₁
  have hv₁0 : v₁ ≠ 0 := fun h => hvX c (sub_eq_zero.1 h)
  have hn : 0 < ‖v₁‖ := norm_pos_iff.2 hv₁0
  set u := ‖v₁‖⁻¹ • v₁ with hu
  have hYX : Y P.T (X x) = X x := by
    have := ku_lin_X hH P.trajectory hY P.T; rwa [ku_xT] at this
  have hYv₁ : Y P.T v₁ = v₁ + β • X x := by
    rw [hv₁, map_sub, map_smul, hYX, hYv]; abel
  have hYu : Y P.T u - u = (‖v₁‖⁻¹ * β) • X x := by
    rw [hu, map_smul, hYv₁, smul_add, smul_smul]; abel
  have hDu : D (P.T, x, u) - u = (‖v₁‖⁻¹ * β) • X x := by
    rw [← hYu, hYe]
  have hds : ∀ (e : ℝ) (w : R4), dot4 (e • w) (X x) = e * dot4 w (X x) := fun e w => by
    simpa using dot4_add_smul w 0 (X x) e 0
  have hz : (x, P.T, u) ∈ C := by
    refine ⟨⟨hx1, ?_, ?_, ?_, ?_⟩, ?_, ⟨haP P, hPA⟩, ?_⟩
    · change Φ P.T x = x
      rw [hfl, ku_xT]
    · change fderiv ℝ H x u = 0
      rw [hu, map_smul, hv₁, map_sub, map_smul, hv, ndg_dH_X]; simp
    · change dot4 u (X x) = 0
      rw [hu, hds, ← kuL_apply, hv₁, map_sub, map_smul, kuL_apply, kuL_apply, hc, smul_eq_mul,
        div_mul_cancel₀ _ hq.ne', sub_self, mul_zero]
    · change dot4 (X x) (X x) • (D (P.T, x, u) - u) = dot4 (D (P.T, x, u) - u) (X x) • X x
      rw [hDu, hds, smul_smul, mul_comm]
    · simpa using (hr x hx1).le
    · rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨z, hzs, hzJ⟩ := mem_iUnion₂.1 (hs hz)
  refine ⟨en ⟨z, hzs⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  set G := g z
  have sG : ContDiff ℝ ∞ G := (hg1 z (hsC z hzs)).1
  intro h0
  apply hzJ
  have hxc := (trajectory_contDiff hH P.trajectory).continuous
  have hdGc : Continuous fun t => fderiv ℝ G (P.x t) :=
    (contDiff_fderiv_of_smooth sG).continuous.comp hxc
  have hYc : Continuous Y := (linearizedFlow_contDiff hH P.trajectory hY).continuous
  have i1 : IntervalIntegrable (fun t => fderiv ℝ G (P.x t) (Y t v)) volume 0 P.T :=
    (hdGc.clm_apply (hYc.clm_apply continuous_const)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => fderiv ℝ G (P.x t) (X (P.x t))) volume 0 P.T :=
    (hdGc.clm_apply (cX.comp hxc)).intervalIntegrable _ _
  have hFTC : ∫ t in (0 : ℝ)..P.T, fderiv ℝ G (P.x t) (X (P.x t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => G (P.x t)) (fun t _ =>
      (sG.differentiable (by simp) (P.x t)).hasFDerivAt.comp_hasDerivAt t (P.trajectory.1 t)) i2,
      ku_xT, sub_self]
  have hInt : ∫ t in (0 : ℝ)..P.T, fderiv ℝ G (Φ t x) (D (t, x, u)) =
      ‖v₁‖⁻¹ * ∫ t in (0 : ℝ)..P.T, fderiv ℝ G (P.x t) (Y t v) := by
    have e : ∀ t, fderiv ℝ G (Φ t x) (D (t, x, u)) = ‖v₁‖⁻¹ * (fderiv ℝ G (P.x t) (Y t v) -
        c * fderiv ℝ G (P.x t) (X (P.x t))) := fun t => by
      have h1 : D (t, x, u) = Y t u := by rw [hYe]
      have h2 : Y t (X x) = X (P.x t) := ku_lin_X hH P.trajectory hY t
      rw [h1, hfl]
      simp only [hu, hv₁, map_smul, map_sub, smul_eq_mul, h2]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 (i2.const_mul c),
      intervalIntegral.integral_const_mul, hFTC, mul_zero, sub_zero]
  change dot4 (X x) (X x) * (∫ t in (0 : ℝ)..P.T, fderiv ℝ G (Φ t x) (D (t, x, u))) -
      dot4 (D (P.T, x, u) - u) (X x) * G x = 0
  rw [hInt, hDu, hds]
  have : (∫ t in (0 : ℝ)..P.T, fderiv ℝ G (P.x t) (Y t v)) = β * G x := by linarith
  rw [this]; ring

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) {r : ℝ}
    (hr : ∀ y, H y = 1 → ‖y‖ < r) {K : Set R4} (hK : IsCompact K) {A : ℝ}
    (hA : ∀ R : PeriodicOrbit H, R.T ≤ A → (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath H R Y 1).mulVec v = v) → R.IsPrime ∧ ∀ t, R.x t ∉ K) :
    ∃ (n : ℕ) (g : Fin n → R4 → ℝ), (∀ i, ContDiff ℝ ∞ (g i) ∧ (∀ y, r ≤ ‖y‖ → g i y = 0) ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, g i y = 0) ∧
      ∀ (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)), P.T ≤ A → IsLinearizedFlow H P.x Y →
      ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      Y P.T v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (Y t v)) - β * g i (P.x 0) ≠ 0 :=
  ku_family hS hr hK hA

end

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- Suppose that every degenerate periodic orbit of `H` of period at most `A` is prime and avoids the compact set
`K`. There are finitely many smooth functions `g i`, supported in the ball of radius `r` and vanishing near
`K`, such that for every periodic orbit of period at most `A` and every degenerate direction `v` at it,
`Y(T) v = v + β X_H`, some `∫₀ᵀ d(g i)(x(t)) Y(t)v dt - β g i (x(0))` is not zero. -/
theorem exists_finite_separating_family (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) {r : ℝ}
    (hr : ∀ y, H y = 1 → ‖y‖ < r) {K : Set R4} (hK : IsCompact K) {A : ℝ}
    (hA : ∀ R : PeriodicOrbit H, R.T ≤ A → (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath H R Y 1).mulVec v = v) → R.IsPrime ∧ ∀ t, R.x t ∉ K) :
    ∃ (n : ℕ) (g : Fin n → R4 → ℝ), (∀ i, ContDiff ℝ ∞ (g i) ∧ (∀ y, r ≤ ‖y‖ → g i y = 0) ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, g i y = 0) ∧
      ∀ (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)), P.T ≤ A → IsLinearizedFlow H P.x Y →
      ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      Y P.T v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (Y t v)) - β * g i (P.x 0) ≠ 0 := by
  first
  | exact _root_.solution H hS hr hK hA
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
