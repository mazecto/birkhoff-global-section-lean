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
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.Thm_ContDiffAt_exists_nhds_measure_zero_not_injective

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

private theorem ku_contDiff_X {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → R4 → ℝ} (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2) :
    ContDiff ℝ ∞ fun q : E × R4 => hamiltonianVectorField (G q.1) q.2 := by
  have e : (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) = fun q => jvec
      ((fderiv ℝ (fun q : E × R4 => G q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ E R4)) := by
    funext q
    rw [hamiltonianVectorField_eq]
    have h1 := (hG.differentiable (by simp) q).hasFDerivAt
    have h2 : HasFDerivAt (fun y : R4 => (q.1, y)) (ContinuousLinearMap.inr ℝ E R4) q.2 :=
      hasFDerivAt_prodMk_right q.1 q.2
    have h3 := HasFDerivAt.comp (g := fun q : E × R4 => G q.1 q.2) q.2 h1 h2
    exact congrArg jvec h3.fderiv
  rw [e]
  exact jvec.contDiff.comp ((hG.fderiv_right le_rfl).clm_comp contDiff_const)

variable {ι : Type*} [Fintype ι]

/-- the finite-parameter family -/
private noncomputable def kuG (H : R4 → ℝ) (g : ι → R4 → ℝ) (ε : ι → ℝ) (y : R4) : ℝ :=
  H y + ∑ i, ε i * g i y

variable {H : R4 → ℝ} {g : ι → R4 → ℝ}

private theorem kuG_zero : kuG H g 0 = H := by funext y; simp [kuG]

private theorem kuG_smooth (hH : ContDiff ℝ ∞ H) (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ContDiff ℝ ∞ fun q : (ι → ℝ) × R4 => kuG H g q.1 q.2 := by
  unfold kuG
  exact (hH.comp contDiff_snd).add (ContDiff.sum fun i _ =>
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul ((hg i).comp contDiff_snd))

private theorem kuG_level {r : ℝ} (hr : ∀ y, H y = 1 → ‖y‖ < r) (hgr : ∀ i y, r ≤ ‖y‖ → g i y = 0)
    (ε : ι → ℝ) (y : R4) (h : kuG H g ε y = 1) : ‖y‖ < r := by
  by_contra hc
  have hc' := not_lt.1 hc
  refine hc (hr y ?_)
  simpa [kuG, fun i => hgr i y hc'] using h

private theorem kuG_X (hH : ContDiff ℝ ∞ H) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (ε : ι → ℝ) (y : R4) :
    hamiltonianVectorField (kuG H g ε) y =
      hamiltonianVectorField H y + ∑ i, ε i • hamiltonianVectorField (g i) y := by
  have h1 : HasFDerivAt (kuG H g ε) (fderiv ℝ H y + ∑ i, ε i • fderiv ℝ (g i) y) y := by
    unfold kuG
    exact (hH.differentiable (by simp) y).hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ =>
      ((hg i).differentiable (by simp) y).hasFDerivAt.const_mul (ε i))
  simp only [hamiltonianVectorField_eq, h1.fderiv, map_add, map_sum, map_smul]

private theorem kuG_DX (hH : ContDiff ℝ ∞ H) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (y : R4) (e : ι → ℝ) (w : R4) :
    fderiv ℝ (fun q : (ι → ℝ) × R4 => hamiltonianVectorField (kuG H g q.1) q.2) (0, y) (e, w) =
      jvec (fderiv ℝ (fderiv ℝ H) y w) + ∑ i, e i • hamiltonianVectorField (g i) y := by
  simp only [kuG_X hH hg]
  have h1 : HasFDerivAt (fun q : (ι → ℝ) × R4 => hamiltonianVectorField H q.2) _ (0, y) :=
    HasFDerivAt.comp (g := hamiltonianVectorField H) ((0 : ι → ℝ), y) (hasFDerivAt_hvf hH y)
      hasFDerivAt_snd
  have h2 : ∀ i, HasFDerivAt (fun q : (ι → ℝ) × R4 => q.1 i • hamiltonianVectorField (g i) q.2) _
      (0, y) := fun i =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) R4)).hasFDerivAt (x := ((0 : ι → ℝ), y))).smul
      (HasFDerivAt.comp (g := hamiltonianVectorField (g i)) ((0 : ι → ℝ), y)
        (hasFDerivAt_hvf (hg i) y) hasFDerivAt_snd)
  have h3 : HasFDerivAt (fun q : (ι → ℝ) × R4 => hamiltonianVectorField H q.2 +
      ∑ i, q.1 i • hamiltonianVectorField (g i) q.2) _ (0, y) :=
    h1.add (HasFDerivAt.fun_sum fun i _ => h2 i)
  rw [h3.fderiv]
  simp

/-- `ω₀` as a bounded bilinear map -/
private noncomputable def kuOmega : R4 →L[ℝ] R4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (R4 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (R4 →L[ℝ] ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ omega0 (by intros; simp [omega0]; ring) (by intros; simp [omega0]; ring)
        (by intros; simp [omega0]; ring) (by intros; simp [omega0]; ring))

private theorem kuOmega_apply (u v : R4) : kuOmega u v = omega0 u v := rfl

private theorem omega0_add_right (u v w : R4) : omega0 u (v + w) = omega0 u v + omega0 u w := by
  simp [omega0]; ring

private theorem omega0_smul_right (u v : R4) (c : ℝ) : omega0 u (c • v) = c * omega0 u v := by
  simp [omega0]; ring

/-- pairing of the parameter derivative of the flow with a solution of the linearized equation -/
private theorem ku_pairing [DecidableEq ι] (hH : ContDiff ℝ ∞ H) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    {Φ : (ι → ℝ) → ℝ → R4 → R4} (hΦ : KUFlow (kuG H g) Φ) {y : ℝ → R4} (hy : IsTrajectory H y)
    (v : R4) (i : ι) (T : ℝ) :
    omega0 (fderiv ℝ (Φ 0 T) (y 0) v)
      (fderiv ℝ (fun q : (ι → ℝ) × R4 => Φ q.1 T q.2) (0, y 0) (Pi.single i 1, 0)) =
      ∫ t in (0 : ℝ)..T, fderiv ℝ (g i) (y t) (fderiv ℝ (Φ 0 t) (y 0) v) := by
  have hy' : IsTrajectory (kuG H g 0) y := by rw [kuG_zero]; exact hy
  have hY : IsLinearizedFlow H y fun t => fderiv ℝ (Φ 0 t) (y 0) := by
    have := hΦ.lin 0 (by simp) y hy'; rwa [kuG_zero] at this
  have hYc : Continuous fun t => fderiv ℝ (Φ 0 t) (y 0) v :=
    (linearizedFlow_contDiff hH hy hY).continuous.clm_apply continuous_const
  have hder : ∀ t, HasDerivAt (fun t => kuOmega (fderiv ℝ (Φ 0 t) (y 0) v)
      (fderiv ℝ (fun q : (ι → ℝ) × R4 => Φ q.1 t q.2) (0, y 0) (Pi.single i 1, 0)))
      (fderiv ℝ (g i) (y t) (fderiv ℝ (Φ 0 t) (y 0) v)) t := by
    intro t
    have h1 := linearizedFlow_hasDerivAt hH hY v t
    have h2 := hΦ.var 0 (by simp) y hy' (Pi.single i 1) 0 t
    rw [kuG_DX hH hg] at h2
    have h3 := (kuOmega.hasFDerivAt.comp_hasDerivAt t h1).clm_apply h2
    refine h3.congr_deriv ?_
    have hsum : ∑ j, (Pi.single i 1 : ι → ℝ) j • hamiltonianVectorField (g j) (y t) =
        hamiltonianVectorField (g i) (y t) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
    rw [hsum]
    simp only [Function.comp_apply, kuOmega_apply, omega0_add_right, hamiltonianVectorField_eq,
      omega0_jvec_right, omega0_jvec_left]
    rw [D2_symm hH]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => hder t)
    ((((contDiff_fderiv_of_smooth (hg i)).continuous.comp
      (trajectory_contDiff hH hy).continuous).clm_apply hYc).intervalIntegrable _ _)
  rw [hint, hΦ.var0 0 (by simp) y hy', map_zero, sub_zero]; rfl

/-- the defining map of periodic orbits near `p` -/
private noncomputable def kuF {E : Type*} (G : E → R4 → ℝ) (Φ : E → ℝ → R4 → R4) (p X : R4)
    (q : E × R4 × ℝ × ℝ) : R4 × ℝ × ℝ :=
  (Φ q.1 q.2.2.1 q.2.1 + q.2.2.2 • p - q.2.1, G q.1 q.2.1, kuL X q.2.1)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → R4 → ℝ}
  {Φ : E → ℝ → R4 → R4}

private theorem kuF_smooth (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2) (hΦ : KUFlow G Φ) (p X : R4) :
    ContDiff ℝ ∞ (kuF G Φ p X) := by
  unfold kuF
  have h1 : ContDiff ℝ ∞ fun q : E × R4 × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : E × R4 × ℝ × ℝ => q.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun q : E × R4 × ℝ × ℝ => q.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact (((hΦ.smooth.comp (contDiff_fst.prodMk (h2.prodMk h1))).add (h3.smul contDiff_const)).sub
    h1).prodMk ((hG.comp (contDiff_fst.prodMk h1)).prodMk ((kuL X).contDiff.comp h1))

private theorem kuF_fderiv (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2) (hΦ : KUFlow G Φ) (p X : R4)
    (ε : E) (x : R4) (T σ : ℝ) (e : E) (w : R4) (τ s : ℝ) :
    fderiv ℝ (kuF G Φ p X) (ε, x, T, σ) (e, w, τ, s) =
      (fderiv ℝ (fun q : E × ℝ × R4 => Φ q.1 q.2.1 q.2.2) (ε, T, x) (e, τ, w) + s • p - w,
        fderiv ℝ (fun q : E × R4 => G q.1 q.2) (ε, x) (e, w), dot4 w X) := by
  have b1 : HasFDerivAt (fun q : E × R4 × ℝ × ℝ => q.2.1) ((ContinuousLinearMap.fst ℝ R4 (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ E (R4 × ℝ × ℝ))) (ε, x, T, σ) :=
    (((ContinuousLinearMap.fst ℝ R4 (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ E (R4 × ℝ × ℝ)))).hasFDerivAt
  have b2 : HasFDerivAt (fun q : E × R4 × ℝ × ℝ => q.2.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ R4 (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ E (R4 × ℝ × ℝ)))) (ε, x, T, σ) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ R4 (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ E (R4 × ℝ × ℝ))))).hasFDerivAt
  have b3 : HasFDerivAt (fun q : E × R4 × ℝ × ℝ => q.2.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ R4 (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ E (R4 × ℝ × ℝ)))) (ε, x, T, σ) :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ R4 (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ E (R4 × ℝ × ℝ))))).hasFDerivAt
  have b0 : HasFDerivAt (fun q : E × R4 × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ E (R4 × ℝ × ℝ))
    (ε, x, T, σ) :=
    ((ContinuousLinearMap.fst ℝ E (R4 × ℝ × ℝ))).hasFDerivAt
  have c1 := HasFDerivAt.comp (g := fun q : E × ℝ × R4 => Φ q.1 q.2.1 q.2.2) (ε, x, T, σ)
    (hΦ.smooth.differentiable (by simp) (ε, T, x)).hasFDerivAt (b0.prodMk (b2.prodMk b1))
  have c2 := HasFDerivAt.comp (g := fun q : E × R4 => G q.1 q.2) (ε, x, T, σ)
    (hG.differentiable (by simp) (ε, x)).hasFDerivAt (b0.prodMk b1)
  have c3 := HasFDerivAt.comp (g := kuL X) (ε, x, T, σ) (kuL X).hasFDerivAt b1
  have h := ((c1.add (b3.smul_const p)).sub b1).prodMk (c2.prodMk c3)
  have h' : fderiv ℝ (kuF G Φ p X) (ε, x, T, σ) = _ := h.fderiv
  rw [h']; rfl

end

private theorem ku_surj [DecidableEq ι] (hS : IsStrictlyStarShapedLevel H) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    {Φ : (ι → ℝ) → ℝ → R4 → R4} (hΦ : KUFlow (kuG H g) Φ) (P : PeriodicOrbit H)
    (hsep : ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      fderiv ℝ (Φ 0 P.T) (P.x 0) v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (fderiv ℝ (Φ 0 t) (P.x 0) v)) -
        β * g i (P.x 0) ≠ 0) :
    Function.Surjective (fderiv ℝ (kuF (kuG H g) Φ (P.x 0) (hamiltonianVectorField H (P.x 0)))
      (0, P.x 0, P.T, 0)) := by
  have hH := hS.1
  have hG := kuG_smooth hH hg
  have hy' : IsTrajectory (kuG H g 0) P.x := by rw [kuG_zero]; exact P.trajectory
  have hY : IsLinearizedFlow H P.x fun t => fderiv ℝ (Φ 0 t) (P.x 0) := by
    have := hΦ.lin 0 (by simp) P.x hy'; rwa [kuG_zero] at this
  set p := P.x 0 with hp
  set X := hamiltonianVectorField H p with hX
  set Y := fderiv ℝ (Φ 0 P.T) p with hYdef
  have hdp : 0 < fderiv ℝ H p p := hS.2.2 _ (P.trajectory.2 0)
  have hYX : Y X = X := by
    have := hΦ.map_X (by simp) hy' P.T
    rwa [kuG_zero, ku_xT] at this
  have hYω : ∀ a b, omega0 (Y a) (Y b) = omega0 a b := fun a b =>
    omega0_linearizedFlow hH hY a b P.T
  have hYd : ∀ a, fderiv ℝ H p (Y a) = fderiv ℝ H p a := fun a => by
    have := dH_linearizedFlow hH P.trajectory hY a P.T
    rwa [ku_xT] at this
  have hωj : ∀ α : R4 →L[ℝ] ℝ, ∀ w, α w = omega0 (jvec (-α)) w := fun α w => by
    rw [omega0_jvec_left]; simp
  have hωz : ∀ u, (∀ w, omega0 u w = 0) → u = 0 := fun u hu => by
    ext i
    fin_cases i
    · simpa [omega0] using hu (Pi.single 1 1)
    · simpa [omega0] using hu (Pi.single 0 1)
    · simpa [omega0] using hu (Pi.single 3 1)
    · simpa [omega0] using hu (Pi.single 2 1)
  have hωX : ∀ w, omega0 X w = -fderiv ℝ H p w := fun w => by
    rw [hX, hamiltonianVectorField_eq]; exact omega0_jvec_left _ _
  have hYs : Function.Surjective Y := by
    have hi : Function.Injective (Y : R4 →ₗ[ℝ] R4) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      refine hωz a fun w => ?_
      have ha' : Y a = 0 := ha
      rw [← hYω, ha']; simp [omega0]
    exact LinearMap.injective_iff_surjective.1 hi
  -- the differential
  have hF : ∀ (e : ι → ℝ) (w : R4) (τ s : ℝ),
      fderiv ℝ (kuF (kuG H g) Φ p X) (0, p, P.T, 0) (e, w, τ, s) =
      (τ • X + fderiv ℝ (fun q : (ι → ℝ) × R4 => Φ q.1 P.T q.2) (0, p) (e, w) + s • p - w,
        fderiv ℝ (fun q : (ι → ℝ) × R4 => kuG H g q.1 q.2) (0, p) (e, w), dot4 w X) := by
    intro e w τ s
    rw [kuF_fderiv hG hΦ]
    have := hΦ.fderiv_all (by simp) hy' P.T e τ w
    rw [kuG_zero, ku_xT] at this
    rw [← this]
  have hGd : ∀ (e : ι → ℝ) (w : R4), fderiv ℝ (fun q : (ι → ℝ) × R4 => kuG H g q.1 q.2) (0, p)
      (e, w) = fderiv ℝ H p w + ∑ i, e i * g i p := by
    intro e w
    have h2 : ∀ i, HasFDerivAt (fun q : (ι → ℝ) × R4 => q.1 i * g i q.2) _ (0, p) := fun i =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) R4)).hasFDerivAt (x := ((0 : ι → ℝ), p))).mul
        ((((hg i).differentiable (by simp) p).hasFDerivAt).comp ((0 : ι → ℝ), p) hasFDerivAt_snd)
    have h1 : HasFDerivAt (fun q : (ι → ℝ) × R4 => H q.2) _ (0, p) :=
      ((hH.differentiable (by simp) p).hasFDerivAt).comp ((0 : ι → ℝ), p) hasFDerivAt_snd
    unfold kuG
    have h3 : HasFDerivAt (fun q : (ι → ℝ) × R4 => H q.2 + ∑ i, q.1 i * g i q.2) _ (0, p) :=
      h1.add (HasFDerivAt.fun_sum fun i _ => h2 i)
    rw [h3.fderiv]
    simp [mul_comm]
  set D := fderiv ℝ (kuF (kuG H g) Φ p X) (0, p, P.T, 0) with hD
  by_contra hns
  have hlt : LinearMap.range (D : ((ι → ℝ) × R4 × ℝ × ℝ) →ₗ[ℝ] R4 × ℝ × ℝ) < ⊤ :=
    lt_top_iff_ne_top.2 fun h => hns (LinearMap.range_eq_top.1 h)
  obtain ⟨Λ, hΛ0, hΛ⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hΛD : ∀ q, Λ (D q) = 0 := fun q => hΛ ⟨q, rfl⟩
  let α : R4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Λ ∘ₗ LinearMap.inl ℝ R4 (ℝ × ℝ))
  set u := jvec (-α) with hu
  set b := Λ (0, 1, 0) with hb
  set c := Λ (0, 0, 1) with hc
  have hsplit : ∀ (w : R4) (m n : ℝ), Λ (w, m, n) = omega0 u w + b * m + c * n := by
    intro w m n
    have e1 : ((w, m, n) : R4 × ℝ × ℝ) = (w, 0) + (m • (0, 1, 0) + n • (0, 0, 1)) := by simp
    rw [e1, map_add, map_add, map_smul, map_smul, ← hωj]
    change Λ (w, 0) + (m • b + n • c) = Λ (w, 0) + b * m + c * n
    simp only [smul_eq_mul]; ring
  have key : ∀ (e : ι → ℝ) (w : R4) (τ s : ℝ),
      omega0 u (τ • X + fderiv ℝ (fun q : (ι → ℝ) × R4 => Φ q.1 P.T q.2) (0, p) (e, w) + s • p - w) +
        b * (fderiv ℝ H p w + ∑ i, e i * g i p) + c * dot4 w X = 0 := by
    intro e w τ s
    have := hΛD (e, w, τ, s)
    rwa [hF, hsplit, hGd] at this
  have hd0 : dot4 (0 : R4) X = 0 := by simp [dot4]
  have k1 : omega0 u p = 0 := by
    have := key 0 0 0 1
    have e0 : (((0 : ι → ℝ), (0 : R4)) : (ι → ℝ) × R4) = 0 := rfl
    simpa [hd0, e0] using this
  have k2 : fderiv ℝ H p u = 0 := by
    have := key 0 0 1 0
    have e0 : (((0 : ι → ℝ), (0 : R4)) : (ι → ℝ) × R4) = 0 := rfl
    have h2 : omega0 u X = 0 := by simpa [hd0, e0] using this
    rw [omega0_antisymm, hωX, neg_neg] at h2; exact h2
  have k3 : ∀ w, omega0 u (Y w - w) + b * fderiv ℝ H p w + c * dot4 w X = 0 := by
    intro w
    have := key 0 w 0 0
    rw [hΦ.fderiv_zero] at this
    simpa using this
  have hXX : fderiv ℝ H p X = 0 := ndg_dH_X p
  have hc0 : c = 0 := by
    have := k3 X
    rw [hYX, sub_self, hXX] at this
    have h0 : omega0 u 0 = 0 := by simp [omega0]
    rw [h0] at this
    have h2 : c * dot4 X X = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right (ku_dot_pos (ku_X_ne hdp)).ne'
  obtain ⟨v, hv⟩ := hYs u
  have hvu : v - u = b • X := by
    refine sub_eq_zero.1 (hωz _ fun w => ?_)
    have h1 := k3 w
    rw [hc0, zero_mul, add_zero] at h1
    have h2 : omega0 u (Y w) = omega0 v w := by rw [← hv, hYω]
    have h3 : omega0 u (Y w - w) = omega0 u (Y w) - omega0 u w := by simp [omega0]; ring
    have h4 : omega0 (v - u - b • X) w = omega0 v w - omega0 u w - b * omega0 X w := by
      simp [omega0]; ring
    rw [h4, hωX]; rw [h3, h2] at h1; linarith
  have hdv : fderiv ℝ H p v = 0 := by rw [← hYd, hv, k2]
  have hYv : Y v = v + (-b) • X := by rw [hv, neg_smul, ← hvu]; abel
  have hall : ∀ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (fderiv ℝ (Φ 0 t) p v)) -
      (-b) * g i p = 0 := by
    intro i
    rw [← ku_pairing hH hg hΦ P.trajectory v i P.T]
    have h1 := key (Pi.single i 1) 0 0 0
    have h2 : ∑ j, (Pi.single i 1 : ι → ℝ) j * g j p = g i p := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
    rw [h2, hd0] at h1
    simp only [zero_smul, zero_add, add_zero, sub_zero, map_zero, mul_zero] at h1
    change omega0 (Y v) _ - _ = 0
    rw [hv]; linarith
  have hvX : ∃ a : ℝ, v = a • X := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hsep v (-b) hdv hcon hYv
    exact hi (hall i)
  obtain ⟨a, ha⟩ := hvX
  have hu2 : u = a • X := by rw [← hv, ha, map_smul, hYX]
  have ha0 : a = 0 := by
    have h1 : omega0 (a • X) p = a * omega0 X p := by simp [omega0]; ring
    rw [hu2, h1, hωX] at k1
    have h2 : a * fderiv ℝ H p p = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right hdp.ne'
  have hu0 : u = 0 := by rw [hu2, ha0, zero_smul]
  have hb0 : b = 0 := by
    rw [ha, ha0, hu0, zero_smul, sub_zero] at hvu
    exact (smul_eq_zero.1 hvu.symm).resolve_right (ku_X_ne hdp)
  refine hΛ0 (LinearMap.ext fun q => ?_)
  obtain ⟨w, m, n⟩ := q
  rw [hsplit, hu0, hb0, hc0]; simp [omega0]


end HryniewiczCriterion

namespace HryniewiczCriterion

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → R4 → ℝ}
  {Φ : E → ℝ → R4 → R4}

private theorem KUFlow.fderiv_comp (h : KUFlow G Φ) (ε : E) (s t : ℝ) (x w : R4) :
    fderiv ℝ (Φ ε (s + t)) x w = fderiv ℝ (Φ ε s) (Φ ε t x) (fderiv ℝ (Φ ε t) x w) := by
  have e : Φ ε (s + t) = Φ ε s ∘ Φ ε t := funext fun x => (h.group ε s t x).symm
  have h1 := (HasFDerivAt.comp (g := Φ ε s) (f := Φ ε t) x
    ((h.smooth_x ε s).differentiable (by simp) _).hasFDerivAt
    ((h.smooth_x ε t).differentiable (by simp) _).hasFDerivAt).fderiv
  rw [e, h1]; rfl

private theorem KUFlow.fderiv_inj (h : KUFlow G Φ) {ε : E} (hε : ‖ε‖ < 1) {y : ℝ → R4}
    (hy : IsTrajectory (G ε) y) (t : ℝ) {a b : R4}
    (hab : fderiv ℝ (Φ ε t) (y 0) a = fderiv ℝ (Φ ε t) (y 0) b) : a = b := by
  have h1 : ∀ w, fderiv ℝ (Φ ε (-t)) (Φ ε t (y 0)) (fderiv ℝ (Φ ε t) (y 0) w) = w := fun w => by
    rw [← h.fderiv_comp, neg_add_cancel]
    have := (h.lin ε hε y hy).1
    simp only at this
    rw [this]; rfl
  rw [← h1 a, hab, h1]

/-- a degenerate orbit gives a kernel vector of the partial differential of `kuF` -/
private theorem ku_kernel (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2) (hΦ : KUFlow G Φ) (p X : R4)
    {ε : E} (hε : ‖ε‖ < 1) (hSε : IsStrictlyStarShapedLevel (G ε)) (R : PeriodicOrbit (G ε))
    (t : ℝ) (hdot : 0 < kuL X (hamiltonianVectorField (G ε) (R.x t)))
    (hinj : Function.Injective fun w : R4 × ℝ × ℝ =>
      fderiv ℝ (kuF G Φ p X) (ε, R.x t, R.T, 0) (0, w))
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow (G ε) R.x Y) (v : Fin 2 → ℝ)
    (hv : (linearizedXiPath (G ε) R Y 1).mulVec v = v) : v = 0 := by
  by_contra hv0
  have hYe : Y = fun t => fderiv ℝ (Φ ε t) (R.x 0) := by
    obtain ⟨Z, -, hu⟩ := ku_exists_flow hSε.1 R.trajectory
    rw [hu _ hY, hu _ (hΦ.lin ε hε _ R.trajectory)]
  obtain ⟨w, c, hw, hwT, hne⟩ := ku_crit2 hSε R hY hv0 hv
  rw [hYe] at hwT
  set Dt := fderiv ℝ (Φ ε t) (R.x 0) with hDt
  set Xq := hamiltonianVectorField (G ε) (R.x t) with hXq
  have hΦt : Φ ε t (R.x 0) = R.x t := by simpa using hΦ.flow ε hε _ R.trajectory t 0
  have hΦT : Φ ε R.T (R.x 0) = R.x 0 := by
    have := hΦ.flow ε hε _ R.trajectory R.T 0; rwa [zero_add, ku_xT] at this
  have hDX : Dt (hamiltonianVectorField (G ε) (R.x 0)) = Xq := hΦ.map_X hε R.trajectory t
  have hA : fderiv ℝ (Φ ε R.T) (R.x t) (Dt w) = Dt w + c • Xq := by
    rw [← hΦt, hDt, ← hΦ.fderiv_comp, add_comm, hΦ.fderiv_comp, hΦT, hwT, map_add, map_smul, ← hDt,
      hDX]
  have hy' := ku_shift_traj R.trajectory t
  have hq0 : (fun s => R.x (s + t)) 0 = R.x t := by simp
  have hqT : R.x (R.T + t) = R.x t := by rw [add_comm]; exact R.periodic t
  have hXT : fderiv ℝ (Φ ε R.T) (R.x t) Xq = Xq := by
    have := hΦ.map_X hε hy' R.T
    simp only [zero_add, hqT] at this
    exact this
  have hdq : fderiv ℝ (G ε) (R.x t) (Dt w) = 0 := by
    have := dH_linearizedFlow hSε.1 R.trajectory (hΦ.lin ε hε _ R.trajectory) w t
    rw [hw] at this; exact this
  set e := -(kuL X (Dt w)) / kuL X Xq with he
  have hz : fderiv ℝ (kuF G Φ p X) (ε, R.x t, R.T, 0) (0, (Dt w + e • Xq, -c, 0)) = 0 := by
    rw [kuF_fderiv hG hΦ]
    have h1 := hΦ.fderiv_all hε hy' R.T 0 (-c) (Dt w + e • Xq)
    simp only [zero_add, hqT] at h1
    rw [h1, hΦ.fderiv_zero, map_add, map_smul, hA, hXT]
    have h2 : fderiv ℝ (fun q : E × R4 => G q.1 q.2) (ε, R.x t) (0, Dt w + e • Xq) =
        fderiv ℝ (G ε) (R.x t) (Dt w + e • Xq) := by
      have h5 := (HasFDerivAt.comp (g := fun q : E × R4 => G q.1 q.2) (R.x t)
        (hG.differentiable (by simp) (ε, R.x t)).hasFDerivAt
        (hasFDerivAt_prodMk_right ε (R.x t))).fderiv
      have h6 : fderiv ℝ (G ε) (R.x t) = _ := h5
      rw [h6]; rfl
    have h3 : fderiv ℝ (G ε) (R.x t) Xq = 0 := ndg_dH_X _
    have h4 : dot4 (Dt w + e • Xq) X = 0 := by
      rw [← kuL_apply, map_add, map_smul, he, smul_eq_mul, div_mul_cancel₀ _ hdot.ne']; ring
    rw [h2, map_add, map_smul, hdq, h3, h4]
    simp only [zero_smul, add_zero, smul_zero, neg_smul]
    refine Prod.ext ?_ rfl
    change -(c • Xq) + (Dt w + c • Xq + e • Xq) - (Dt w + e • Xq) = 0
    abel
  have h0 : (Dt w + e • Xq, -c, (0 : ℝ)) = (0 : R4 × ℝ × ℝ) := hinj (by
    change fderiv ℝ (kuF G Φ p X) (ε, R.x t, R.T, 0) (0, (Dt w + e • Xq, -c, 0)) =
      fderiv ℝ (kuF G Φ p X) (ε, R.x t, R.T, 0) (0, 0)
    rw [hz]; exact (map_zero _).symm)
  have h1 : Dt w + e • Xq = 0 := congrArg Prod.fst h0
  refine hne (-e) (hΦ.fderiv_inj hε R.trajectory t ?_)
  rw [← hDt, map_smul, hDX, neg_smul]
  exact eq_neg_of_add_eq_zero_left h1

end

variable {ι : Type*} [Fintype ι] {H : R4 → ℝ} {g : ι → R4 → ℝ}

private theorem ku_local (hS : IsStrictlyStarShapedLevel H) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    {Φ : (ι → ℝ) → ℝ → R4 → R4} (hΦ : KUFlow (kuG H g) Φ) (P : PeriodicOrbit H)
    (hsep : ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      fderiv ℝ (Φ 0 P.T) (P.x 0) v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (fderiv ℝ (Φ 0 t) (P.x 0) v)) -
        β * g i (P.x 0) ≠ 0) :
    ∃ N : Set (ι → ℝ), volume N = 0 ∧ ∃ W ∈ 𝓝 ((0 : ι → ℝ), P.x 0, P.T), ∀ ε ∉ N,
      IsStrictlyStarShapedLevel (kuG H g ε) → ∀ R : PeriodicOrbit (kuG H g ε),
      (ε, R.x 0, R.T) ∈ W → ∀ Y : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow (kuG H g ε) R.x Y →
        ∀ v : Fin 2 → ℝ, (linearizedXiPath (kuG H g ε) R Y 1).mulVec v = v → v = 0 := by
  classical
  have hH := hS.1
  have hG := kuG_smooth hH hg
  have hs := ku_surj hS hg hΦ P hsep
  have hy' : IsTrajectory (kuG H g 0) P.x := by rw [kuG_zero]; exact P.trajectory
  have hS0 : IsStrictlyStarShapedLevel (kuG H g 0) := by rw [kuG_zero]; exact hS
  set p := P.x 0 with hp
  set X := hamiltonianVectorField H p with hX
  have hX0 : X ≠ 0 := ku_X_ne (hS.2.2 _ (P.trajectory.2 0))
  obtain ⟨O, hO, hN⟩ := ContDiffAt.exists_nhds_measure_zero_not_injective
    (volume : Measure (ι → ℝ)) (U := R4 × ℝ × ℝ) (W := R4 × ℝ × ℝ) rfl
    (F := kuF (kuG H g) Φ p X) (p₀ := (0, p, P.T, 0))
    ((kuF_smooth hG hΦ p X).contDiffAt.of_le (by simp)) hs
  refine ⟨_, hN, ?_⟩
  have hΦ00 : Φ 0 0 p = p := by simpa using hΦ.flow 0 (by simp) _ hy' 0 0
  have hΦT : Φ 0 P.T p = p := by
    have := hΦ.flow 0 (by simp) _ hy' P.T 0; rwa [zero_add, ku_xT] at this
  have hFp : kuF (kuG H g) Φ p X (0, p, P.T, 0) = (0, 1, kuL X p) := by
    simp only [kuF, hΦT, kuG_zero]
    rw [show H p = 1 from P.trajectory.2 0]; simp
  -- continuity
  have hcΦ : Continuous fun z : ℝ × (ι → ℝ) × R4 × ℝ => Φ z.2.1 z.1 z.2.2.1 :=
    hΦ.smooth.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hcm : Continuous fun z : ℝ × (ι → ℝ) × R4 × ℝ =>
      ((z.2.1, Φ z.2.1 z.1 z.2.2.1, z.2.2.2, 0) : (ι → ℝ) × R4 × ℝ × ℝ) :=
    (continuous_fst.comp continuous_snd).prodMk (hcΦ.prodMk
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk continuous_const))
  have hcX : Continuous fun z : ℝ × (ι → ℝ) × R4 × ℝ =>
      kuL X (hamiltonianVectorField (kuG H g z.2.1) (Φ z.2.1 z.1 z.2.2.1)) :=
    (kuL X).continuous.comp ((ku_contDiff_X hG).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk hcΦ))
  have e1 : ∀ᶠ z : ℝ × (ι → ℝ) × R4 × ℝ in 𝓝 (0, 0, p, P.T),
      ((z.2.1, Φ z.2.1 z.1 z.2.2.1, z.2.2.2, 0) : (ι → ℝ) × R4 × ℝ × ℝ) ∈ O ∧
      0 < kuL X (hamiltonianVectorField (kuG H g z.2.1) (Φ z.2.1 z.1 z.2.2.1)) := by
    refine (hcm.continuousAt.eventually ?_).and (hcX.continuousAt.eventually (lt_mem_nhds ?_))
    · simp only [hΦ00]; exact hO
    · simp only [hΦ00, kuG_zero]; exact ku_dot_pos hX0
  rw [nhds_prod_eq, eventually_prod_iff] at e1
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := e1
  obtain ⟨δ, hδ, hpa⟩ := Metric.eventually_nhds_iff.1 hpa
  have hsec := ku_to_section hΦ hS0 hy' hδ
  rw [kuG_zero] at hsec
  have c1 : Tendsto (fun z : (ι → ℝ) × R4 × ℝ => (z.1, z.2.1)) (𝓝 (0, p, P.T)) (𝓝 (0, p)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
  have c2 : ∀ᶠ z : (ι → ℝ) × R4 × ℝ in 𝓝 (0, p, P.T), ‖z.1‖ < 1 :=
    (continuous_fst.norm.tendsto ((0 : ι → ℝ), p, P.T)).eventually (gt_mem_nhds (by simp))
  refine ⟨_, (c1.eventually hsec).and (hpb.and c2), fun ε hεN hSε R hR Y hY v hv => ?_⟩
  obtain ⟨⟨t, ht, hdt⟩, hb, hε⟩ := hR
  have hC := hab (hpa (y := t) (by simpa [Real.dist_eq] using ht)) hb
  have hΦt : Φ ε t (R.x 0) = R.x t := by simpa using hΦ.flow ε hε _ R.trajectory t 0
  have hΦR : Φ ε R.T (R.x t) = R.x t := by
    rw [hΦ.flow ε hε _ R.trajectory, R.periodic]
  dsimp only at hC hdt
  rw [hΦt] at hC hdt
  refine ku_kernel hG hΦ p X hε hSε R t hC.2 ?_ Y hY v hv
  by_contra hni
  refine hεN ⟨(R.x t, R.T, 0), hC.1, ?_, hni⟩
  rw [hFp]
  simp only [kuF, hΦR]
  rw [show kuG H g ε (R.x t) = 1 from R.trajectory.2 t, kuL_apply, kuL_apply, hdt]; simp; rfl


private theorem exists_null_forall_nondegenerate_near_aux (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (g : ι → R4 → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgs : ∀ i, HasCompactSupport (g i))
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (hsep : ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      Y P.T v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (Y t v)) - β * g i (P.x 0) ≠ 0) :
    ∃ N : Set (ι → ℝ), volume N = 0 ∧ ∃ W ∈ 𝓝 ((0 : ι → ℝ), P.x 0, P.T), ∀ ε ∉ N,
      IsStrictlyStarShapedLevel (fun y => H y + ∑ i, ε i * g i y) →
      ∀ R : PeriodicOrbit (fun y => H y + ∑ i, ε i * g i y), (ε, R.x 0, R.T) ∈ W →
      ∀ Y' : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow (fun y => H y + ∑ i, ε i * g i y) R.x Y' →
      ∀ v : Fin 2 → ℝ,
        (linearizedXiPath (fun y => H y + ∑ i, ε i * g i y) R Y' 1).mulVec v = v → v = 0 := by
  have hSc : IsCompact (energySurface H) := FiniteEnergyPlane.isCompact_energySurface (n := 1) H hS
  obtain ⟨r, hr⟩ := (hSc.union (isCompact_iUnion fun i => hgs i)).isBounded.exists_norm_le
  obtain ⟨Φ, hΦ⟩ := ku_exists_KUFlow (kuG H g) (kuG_smooth hS.1 hg) (r + 1)
    (kuG_level (fun y hy => by linarith [hr y (Or.inl hy)]) fun i y hy => by
      by_contra h0
      linarith [hr y (Or.inr (mem_iUnion.2 ⟨i, subset_tsupport _ h0⟩))])
  have hy' : IsTrajectory (kuG H g 0) P.x := by rw [kuG_zero]; exact P.trajectory
  have hY2 : IsLinearizedFlow H P.x fun t => fderiv ℝ (Φ 0 t) (P.x 0) := by
    have := hΦ.lin 0 (by simp) P.x hy'; rwa [kuG_zero] at this
  obtain ⟨Z, -, hu⟩ := ku_exists_flow hS.1 P.trajectory
  have e : (fun t => fderiv ℝ (Φ 0 t) (P.x 0)) = Y := by rw [hu _ hY, hu _ hY2]
  have e' : ∀ t, fderiv ℝ (Φ 0 t) (P.x 0) = Y t := fun t => congrFun e t
  exact ku_local hS hg hΦ P (by simp only [e']; exact hsep)

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution {ι : Type*} [Fintype ι] (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (g : ι → R4 → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgs : ∀ i, HasCompactSupport (g i))
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (hsep : ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      Y P.T v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (Y t v)) - β * g i (P.x 0) ≠ 0) :
    ∃ N : Set (ι → ℝ), volume N = 0 ∧ ∃ W ∈ 𝓝 ((0 : ι → ℝ), P.x 0, P.T), ∀ ε ∉ N,
      IsStrictlyStarShapedLevel (fun y => H y + ∑ i, ε i * g i y) →
      ∀ R : PeriodicOrbit (fun y => H y + ∑ i, ε i * g i y), (ε, R.x 0, R.T) ∈ W →
      ∀ Y' : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow (fun y => H y + ∑ i, ε i * g i y) R.x Y' →
      ∀ v : Fin 2 → ℝ,
        (linearizedXiPath (fun y => H y + ∑ i, ε i * g i y) R Y' 1).mulVec v = v → v = 0 :=
  exists_null_forall_nondegenerate_near_aux H hS g hg hgs P Y hY hsep

end

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- Let `P` be a periodic orbit of `H` and `g i` finitely many functions such that for every degenerate direction
`v` at `P`, `Y(T) v = v + β X_H`, some `∫₀ᵀ d(g i)(x(t)) Y(t)v dt - β g i (x(0))` is not zero. For almost every
`ε` the periodic orbits of `H + ∑ εᵢ gᵢ` near `P`, with `ε` near `0`, are non-degenerate. -/
theorem exists_null_forall_nondegenerate_near {ι : Type*} [Fintype ι] (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (g : ι → R4 → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgs : ∀ i, HasCompactSupport (g i))
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (hsep : ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      Y P.T v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (Y t v)) - β * g i (P.x 0) ≠ 0) :
    ∃ N : Set (ι → ℝ), volume N = 0 ∧ ∃ W ∈ 𝓝 ((0 : ι → ℝ), P.x 0, P.T), ∀ ε ∉ N,
      IsStrictlyStarShapedLevel (fun y => H y + ∑ i, ε i * g i y) →
      ∀ R : PeriodicOrbit (fun y => H y + ∑ i, ε i * g i y), (ε, R.x 0, R.T) ∈ W →
      ∀ Y' : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow (fun y => H y + ∑ i, ε i * g i y) R.x Y' →
      ∀ v : Fin 2 → ℝ,
        (linearizedXiPath (fun y => H y + ∑ i, ε i * g i y) R Y' 1).mulVec v = v → v = 0 := by
  first
  | exact _root_.solution H hS g hg hgs P Y hY hsep
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
