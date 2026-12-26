import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Theorems.Thm_IteratedFDeriv_tendstoUniformlyOn_fderiv
import Theorems.Thm_LipschitzOnWith_exists_limit_solution_of_tendstoUniformlyOn
import Theorems.Thm_Function_Periodic_of_tendstoLocallyUniformly
import Theorems.Thm_StarShapedLevel_eventually_uniform_bounds

section


open Filter Topology Set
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

private theorem ba_omega0_X {H : R4 → ℝ} (y : R4) :
    omega0 y (hamiltonianVectorField H y) = fderiv ℝ H y y := by
  rw [hamiltonianVectorField_eq]; exact omega0_jvec_right _ _

private theorem ba_of_zero {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : E → F} {fs : ι → E → F}
    {S : Set E}
    (h : TendstoUniformlyOn (fun k => iteratedFDeriv ℝ 0 (fs k)) (iteratedFDeriv ℝ 0 f) l S) :
    TendstoUniformlyOn fs f l S := by
  have h2 := (continuousMultilinearCurryFin0 ℝ E F).isometry.uniformContinuous.comp_tendstoUniformlyOn h
  simpa [Function.comp_def] using h2

private theorem ba_joint {E : Type*} [NormedAddCommGroup E] {F : Type*} [UniformSpace F] {f : E → F} {fs : ℕ → E → F} (hf : Continuous f)
    (h : TendstoLocallyUniformly fs f atTop) {ι : Type*} {l : Filter ι} {κ : ι → ℕ} {z : ι → E}
    {x : E} (hκ : Tendsto κ l atTop) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun p => fs (κ p) (z p)) l (𝓝 (f x)) := by
  refine tendsto_comp_of_locally_uniform_limit (F := fun p => fs (κ p)) (f := f)
    hf.continuousAt hz ?_
  intro u hu
  obtain ⟨s, hs, he⟩ := h u hu x
  exact ⟨s, hs, hκ.eventually he⟩

private theorem ba_jets {H : R4 → ℝ} {Hs : ℕ → R4 → ℝ}
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K) :
    TendstoLocallyUniformly Hs H atTop ∧
    TendstoLocallyUniformly (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) atTop ∧
    TendstoLocallyUniformly (fun k => fderiv ℝ (fderiv ℝ (Hs k))) (fderiv ℝ (fderiv ℝ H)) atTop := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [tendstoLocallyUniformly_iff_forall_isCompact] <;> intro K hK
  · exact ba_of_zero (hconv 0 K hK)
  · exact ba_of_zero
      (IteratedFDeriv.tendstoUniformlyOn_fderiv 0 (hconv 1 K hK))
  · exact ba_of_zero (IteratedFDeriv.tendstoUniformlyOn_fderiv 0
      (IteratedFDeriv.tendstoUniformlyOn_fderiv 1 (hconv 2 K hK)))

end HryniewiczCriterion

namespace HryniewiczCriterion

private theorem ba_period_le {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) (P : PeriodicOrbit H) {A c : ℝ}
    (hc : 0 < c) (hP : ∀ t, c ≤ fderiv ℝ H (P.x t) (P.x t))
    (hA : (∫ t in (0 : ℝ)..P.T, liouvilleForm (P.x t) (deriv P.x t)) ≤ A) : P.T ≤ 2 * A / c := by
  have hxc : Continuous P.x := (trajectory_contDiff hH P.trajectory).continuous
  have e : ∀ t, liouvilleForm (P.x t) (deriv P.x t) = fderiv ℝ H (P.x t) (P.x t) / 2 := fun t => by
    rw [(P.trajectory.1 t).deriv, liouvilleForm_eq, ba_omega0_X]
  simp_rw [e] at hA
  have hcont : Continuous fun t => fderiv ℝ H (P.x t) (P.x t) / 2 :=
    ((((contDiff_fderiv_of_smooth hH).continuous.comp hxc).clm_apply hxc)).div_const 2
  have h1 : (∫ _ in (0 : ℝ)..P.T, c / 2) ≤ ∫ t in (0 : ℝ)..P.T, fderiv ℝ H (P.x t) (P.x t) / 2 :=
    intervalIntegral.integral_mono_on P.T_pos.le (by simp) (hcont.intervalIntegrable _ _)
      fun t _ => by linarith [hP t]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [le_div_iff₀ hc]
  linarith

private theorem ba_hvf_ne_zero {H : R4 → ℝ} (hS : IsStrictlyStarShapedLevel H) {y : R4} (hy : H y = 1) :
    hamiltonianVectorField H y ≠ 0 := by
  intro h0
  have h := ba_omega0_X (H := H) y
  rw [h0] at h
  have : omega0 y 0 = 0 := by simp [omega0]
  linarith [hS.2.2 y hy]

private theorem exists_subseq_tendsto_periodicOrbit_aux (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (R : ∀ k, PeriodicOrbit (Hs k)) (A : ℝ)
    (hA : ∀ k, (∫ t in (0 : ℝ)..(R k).T, liouvilleForm ((R k).x t) (deriv (R k).x t)) ≤ A) :
    ∃ (P : PeriodicOrbit H) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => (R (φ j)).T) atTop (𝓝 P.T) ∧
      TendstoLocallyUniformly (fun j => (R (φ j)).x) P.x atTop := by
  obtain ⟨j0, j1, -⟩ := ba_jets hconv
  obtain ⟨a, b, c, ha, hc, hev⟩ := StarShapedLevel.eventually_uniform_bounds (hS.1.of_le (by simp)) hS.2.1
    hS.2.2 (fun k => (hSk k).1.differentiable (by simp)) (fun k => (hSk k).2.1)
    (fun k => (hSk k).2.2) j0 j1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hbd : ∀ k ≥ N, ∀ t, (R k).x t ∈ Metric.closedBall (0 : R4) b := fun k hk t => by
    simpa using (hN k hk _ ((R k).trajectory.2 t)).2.1
  have hT : ∀ k ≥ N, (R k).T ≤ 2 * A / c := fun k hk =>
    ba_period_le (hSk k).1 (R k) hc (fun t => (hN k hk _ ((R k).trajectory.2 t)).2.2) (hA k)
  obtain ⟨⟨p, T₀⟩, hpT, ψ, hψ, hlim⟩ :=
    ((isCompact_closedBall (0 : R4) b).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * A / c))).tendsto_subseq
      (x := fun j => ((R (j + N)).x 0, (R (j + N)).T))
      (fun j => ⟨hbd _ (Nat.le_add_left _ _) 0, (R _).T_pos.le, hT _ (Nat.le_add_left _ _)⟩)
  have hφ : StrictMono fun j => ψ j + N := fun i j hij => Nat.add_lt_add_right (hψ hij) N
  have hp : Tendsto (fun j => (R (ψ j + N)).x 0) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hlim
  have hTl : Tendsto (fun j => (R (ψ j + N)).T) atTop (𝓝 T₀) := (continuous_snd.tendsto _).comp hlim
  have hX : ContDiff ℝ ∞ (hamiltonianVectorField H) := contDiff_hvf hS.1
  obtain ⟨K, hK⟩ := ((hX.of_le (m := 1) (by simp)).contDiffOn
    (s := Metric.closedBall (0 : R4) b)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hXs : TendstoUniformlyOn (fun j => hamiltonianVectorField (Hs (ψ j + N)))
      (hamiltonianVectorField H) atTop (Metric.closedBall (0 : R4) b) := by
    have h1 := (tendstoLocallyUniformly_iff_forall_isCompact.1 j1) _ (isCompact_closedBall (0 : R4) b)
    have h2 := jvec.uniformContinuous.comp_tendstoUniformlyOn h1
    simp_rw [hamiltonianVectorField_eq]
    intro u hu
    exact hφ.tendsto_atTop.eventually (h2 u hu)
  obtain ⟨y, hy, hyS, hy0, hloc⟩ :=
    LipschitzOnWith.exists_limit_solution_of_tendstoUniformlyOn hK Metric.isClosed_closedBall hXs
      (fun j => (R (ψ j + N)).x) (fun j t => (R _).trajectory.1 t)
      (fun j t => hbd _ (Nat.le_add_left _ _) t) p hp
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hy1 : ∀ t, H (y t) = 1 := fun t => by
    have h1 : Tendsto (fun j => Hs (ψ j + N) ((R (ψ j + N)).x t)) atTop (𝓝 (H (y t))) :=
      ba_joint hS.1.continuous j0 hφ.tendsto_atTop
        (hloc.tendsto_comp hyc.continuousAt tendsto_const_nhds)
    simp only [fun j => (R (ψ j + N)).trajectory.2 t] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1 |>.symm
  obtain ⟨hper, hcst⟩ := Function.Periodic.of_tendstoLocallyUniformly hloc hyc hTl
    (fun j => (R _).T_pos) (fun j => (R _).periodic)
  have hT0 : 0 < T₀ := by
    refine lt_of_le_of_ne hpT.2.1 fun h0 => ?_
    have h1 : y = fun _ => y 0 := funext (hcst h0.symm)
    have h2 := hy 0
    rw [h1] at h2
    exact ba_hvf_ne_zero hS (hy1 0) (h2.unique (hasDerivAt_const _ _))
  exact ⟨⟨y, T₀, hT0, ⟨hy, hy1⟩, hper⟩, _, hφ, hTl, hloc⟩

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (R : ∀ k, PeriodicOrbit (Hs k)) (A : ℝ)
    (hA : ∀ k, (∫ t in (0 : ℝ)..(R k).T, liouvilleForm ((R k).x t) (deriv (R k).x t)) ≤ A) :
    ∃ (P : PeriodicOrbit H) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => (R (φ j)).T) atTop (𝓝 P.T) ∧
      TendstoLocallyUniformly (fun j => (R (φ j)).x) P.x atTop :=
  exists_subseq_tendsto_periodicOrbit_aux H hS Hs hSk hconv R A hA

end

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- Compactness of periodic orbits of bounded action under `C^∞_loc` convergence of Hamiltonians with strictly
star-shaped levels: a subsequence converges, with its periods, to a periodic orbit of the limit. -/
theorem exists_subseq_tendsto_periodicOrbit (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (R : ∀ k, PeriodicOrbit (Hs k)) (A : ℝ)
    (hA : ∀ k, (∫ t in (0 : ℝ)..(R k).T, liouvilleForm ((R k).x t) (deriv (R k).x t)) ≤ A) :
    ∃ (P : PeriodicOrbit H) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => (R (φ j)).T) atTop (𝓝 P.T) ∧
      TendstoLocallyUniformly (fun j => (R (φ j)).x) P.x atTop := by
  first
  | exact _root_.solution H hS Hs hSk hconv R A hA
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
