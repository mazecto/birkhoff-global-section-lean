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
import Theorems.Thm_LinearODE_tendstoUniformlyOn_solution
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_isSymplecticPath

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

private theorem ba_conv_on {F : Type*} [PseudoMetricSpace F] {f : ℝ → F} {fs : ℕ → ℝ → F} {s : Set ℝ}
    (hs : IsCompact s) (hf : ContinuousOn f s)
    (h : ∀ t ∈ s, Tendsto (fun p : ℕ × ℝ => fs p.1 p.2) (atTop ×ˢ 𝓝[s] t) (𝓝 (f t))) :
    TendstoUniformlyOn fs f atTop s := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  have h1 : Tendsto (fun p : ℕ × ℝ => f p.2) (atTop ×ˢ 𝓝[s] t) (𝓝 (f t)) :=
    (hf t ht).tendsto.comp tendsto_snd
  exact (h1.prodMk_nhds (h t ht)).mono_right (nhds_le_uniformity _)

section tend
variable {ι : Type*} {l : Filter ι} {G : ι → R4 → ℝ} {H : R4 → ℝ} {z : ι → R4} {z₀ : R4}

private theorem ba_tendsto_smul_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ι → E →L[ℝ] ℝ} {L₀ : E →L[ℝ] ℝ} {v : ι → E} {v₀ : E} (hL : Tendsto L l (𝓝 L₀))
    (hv : Tendsto v l (𝓝 v₀)) : Tendsto (fun p => L p (v p)) l (𝓝 (L₀ v₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (L₀, v₀)).comp (hL.prodMk_nhds hv)

private theorem ba_continuous_euclidNorm : Continuous euclidNorm := by
  unfold euclidNorm dot4; fun_prop

private theorem ba_continuous_quatQ1 : Continuous quatQ1 := by
  unfold quatQ1
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

private theorem ba_continuous_quatQ2 : Continuous quatQ2 := by
  unfold quatQ2
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

private theorem ba_euclidNorm_ne_zero {x : R4} (hx : x ≠ 0) : euclidNorm x ≠ 0 := by
  intro h
  apply hx
  have h0 : 0 ≤ dot4 x x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : dot4 x x = 0 := (Real.sqrt_eq_zero h0).1 h
  funext i
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h1 i
    (Finset.mem_univ i))

private theorem ba_tendsto_frame {Q : R4 → R4} (hQ : Continuous Q) (hz : Tendsto z l (𝓝 z₀))
    (hL : Tendsto (fun p => fderiv ℝ (G p) (z p)) l (𝓝 (fderiv ℝ H z₀)))
    (h0 : fderiv ℝ H z₀ z₀ ≠ 0) :
    Tendsto (fun p => (euclidNorm (z p))⁻¹ • xiFrameRaw (G p) Q (z p)) l
      (𝓝 ((euclidNorm z₀)⁻¹ • xiFrameRaw H Q z₀)) := by
  have hz0 : z₀ ≠ 0 := by rintro rfl; simp at h0
  have hq := (hQ.tendsto z₀).comp hz
  unfold xiFrameRaw
  exact (((ba_continuous_euclidNorm.tendsto z₀).comp hz).inv₀ (ba_euclidNorm_ne_zero hz0)).smul
    (hq.sub (((ba_tendsto_smul_inv hL hq).div (ba_tendsto_smul_inv hL hz) h0).smul hz))

private theorem ba_tendsto_omega0 {u v : ι → R4} {u₀ v₀ : R4} (hu : Tendsto u l (𝓝 u₀))
    (hv : Tendsto v l (𝓝 v₀)) : Tendsto (fun p => omega0 (u p) (v p)) l (𝓝 (omega0 u₀ v₀)) := by
  have a := tendsto_pi_nhds.1 hu
  have b := tendsto_pi_nhds.1 hv
  unfold omega0
  exact ((((a 0).mul (b 1)).sub ((a 1).mul (b 0))).add ((a 2).mul (b 3))).sub ((a 3).mul (b 2))

private theorem ba_tendsto_liouville {u v : ι → R4} {u₀ v₀ : R4} (hu : Tendsto u l (𝓝 u₀))
    (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun p => liouvilleForm (u p) (v p)) l (𝓝 (liouvilleForm u₀ v₀)) := by
  simp only [liouvilleForm_eq]
  exact (ba_tendsto_omega0 hu hv).div_const 2

private theorem ba_tendsto_proj {X v : ι → R4} {X₀ v₀ : R4} (hz : Tendsto z l (𝓝 z₀))
    (hX : Tendsto X l (𝓝 X₀)) (hv : Tendsto v l (𝓝 v₀)) (hne : liouvilleForm z₀ X₀ ≠ 0) :
    Tendsto (fun p => v p - (liouvilleForm (z p) (v p) / liouvilleForm (z p) (X p)) • X p) l
      (𝓝 (v₀ - (liouvilleForm z₀ v₀ / liouvilleForm z₀ X₀) • X₀)) := by
  have a1 := ba_tendsto_liouville hz hv
  have a2 := ba_tendsto_liouville hz hX
  exact hv.sub ((a1.div a2 hne).smul hX)

private theorem ba_tendsto_coords (hz : Tendsto z l (𝓝 z₀))
    (hL : Tendsto (fun p => fderiv ℝ (G p) (z p)) l (𝓝 (fderiv ℝ H z₀)))
    (h0 : fderiv ℝ H z₀ z₀ ≠ 0) {v : ι → R4} {v₀ : R4} (hv : Tendsto v l (𝓝 v₀)) (i : Fin 2) :
    Tendsto (fun p => xiCoords (G p) (z p) (reebProjection (G p) (z p) (v p)) i) l
      (𝓝 (xiCoords H z₀ (reebProjection H z₀ v₀) i)) := by
  have hX : Tendsto (fun p => hamiltonianVectorField (G p) (z p)) l
      (𝓝 (hamiltonianVectorField H z₀)) := by
    simp only [hamiltonianVectorField_eq]
    exact (jvec.continuous.tendsto (fderiv ℝ H z₀)).comp hL
  have hne : liouvilleForm z₀ (hamiltonianVectorField H z₀) ≠ 0 := by
    rw [liouvilleForm_eq, ba_omega0_X]
    exact div_ne_zero h0 two_ne_zero
  have hr : Tendsto (fun p => reebProjection (G p) (z p) (v p)) l (𝓝 (reebProjection H z₀ v₀)) :=
    ba_tendsto_proj hz hX hv hne
  have f1 : Tendsto (fun p => xiFrame1 (G p) (z p)) l (𝓝 (xiFrame1 H z₀)) :=
    ba_tendsto_frame ba_continuous_quatQ2 hz hL h0
  have f2 : Tendsto (fun p => xiFrame2 (G p) (z p)) l (𝓝 (xiFrame2 H z₀)) :=
    ba_tendsto_frame ba_continuous_quatQ1 hz hL h0
  have g1 := ba_tendsto_omega0 hr f2
  have g2 := ba_tendsto_omega0 f1 hr
  fin_cases i
  · exact g1
  · exact g2

end tend

private theorem tendstoUniformlyOn_linearizedXiPath_aux (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (P : PeriodicOrbit H) (R : ∀ k, PeriodicOrbit (Hs k))
    (hT : Tendsto (fun k => (R k).T) atTop (𝓝 P.T))
    (hx : TendstoLocallyUniformly (fun k => (R k).x) P.x atTop)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (Ys : ℕ → ℝ → (R4 →L[ℝ] R4)) (hYs : ∀ k, IsLinearizedFlow (Hs k) (R k).x (Ys k)) :
    TendstoUniformlyOn (fun k t i j => linearizedXiPath (Hs k) (R k) (Ys k) t i j)
      (fun t i j => linearizedXiPath H P Y t i j) atTop (Icc 0 1) := by
  obtain ⟨-, j1, j2⟩ := ba_jets hconv
  have hxc : Continuous P.x := (trajectory_contDiff hS.1 P.trajectory).continuous
  have hYc : Continuous Y := (linearizedFlow_contDiff hS.1 P.trajectory hY).continuous
  have hd1 := (contDiff_fderiv_of_smooth hS.1).continuous
  have hd2 := (contDiff_fderiv2_of_smooth hS.1).continuous
  have hxj : ∀ {ι : Type} {l : Filter ι} {κ : ι → ℕ} {g : ι → ℝ} {t : ℝ}, Tendsto κ l atTop →
      Tendsto g l (𝓝 t) → Tendsto (fun p => (R (κ p)).x (g p)) l (𝓝 (P.x t)) :=
    fun hκ hg => ba_joint hxc hx hκ hg
  -- the linearized flows
  set M : ℝ := P.T + 1 with hM
  have hYu : TendstoUniformlyOn Ys Y atTop (Icc 0 M) := by
    let Q : (R4 →L[ℝ] R4) →L[ℝ] (R4 →L[ℝ] R4) →L[ℝ] (R4 →L[ℝ] R4) :=
      ContinuousLinearMap.compL ℝ R4 R4 R4
    let J : (R4 →L[ℝ] R4 →L[ℝ] ℝ) →L[ℝ] (R4 →L[ℝ] R4) :=
      ContinuousLinearMap.compL ℝ R4 (R4 →L[ℝ] ℝ) R4 jvec
    refine LinearODE.tendstoUniformlyOn_solution
      (A := fun t => Q (J (fderiv ℝ (fderiv ℝ H) (P.x t))))
      (As := fun k t => Q (J (fderiv ℝ (fderiv ℝ (Hs k)) ((R k).x t))))
      (Q.continuous.comp (J.continuous.comp (hd2.comp hxc))).continuousOn ?_
      (fun t _ => ?_) (fun k t _ => ?_) ?_
    · refine ba_conv_on isCompact_Icc
        (Q.continuous.comp (J.continuous.comp (hd2.comp hxc))).continuousOn fun t _ => ?_
      have h1 : Tendsto (fun p : ℕ × ℝ => (R p.1).x p.2) (atTop ×ˢ 𝓝[Icc 0 M] t) (𝓝 (P.x t)) :=
        hxj tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have h2 : Tendsto (fun p : ℕ × ℝ => fderiv ℝ (fderiv ℝ (Hs p.1)) ((R p.1).x p.2))
          (atTop ×ˢ 𝓝[Icc 0 M] t) (𝓝 (fderiv ℝ (fderiv ℝ H) (P.x t))) :=
        ba_joint hd2 j2 tendsto_fst h1
      exact ((Q.continuous.comp J.continuous).tendsto _).comp h2
    · have h := hY.2 t
      rw [fderiv_hvf hS.1] at h
      exact h
    · have h := (hYs k).2 t
      rw [fderiv_hvf (hSk k).1] at h
      exact h
    · simp only [(hYs _).1, hY.1]
      exact tendsto_const_nhds
  have hsm := (linearizedXiPath_isSymplecticPath H hS P Y hY).1.continuousOn
  refine ba_conv_on isCompact_Icc hsm fun t ht => ?_
  set l : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝[Icc 0 1] t with hl
  have hf : Tendsto (Prod.fst : ℕ × ℝ → ℕ) l atTop := tendsto_fst
  have hs : Tendsto (Prod.snd : ℕ × ℝ → ℝ) l (𝓝[Icc 0 1] t) := tendsto_snd
  have hTt : Tendsto (fun p : ℕ × ℝ => (R p.1).T * p.2) l (𝓝 (P.T * t)) :=
    (hT.comp hf).mul (hs.mono_right nhdsWithin_le_nhds)
  have hTt' : Tendsto (fun p : ℕ × ℝ => (R p.1).T * p.2) l (𝓝[Icc 0 M] (P.T * t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hTt, ?_⟩
    filter_upwards [hs.eventually self_mem_nhdsWithin,
      (hT.comp hf).eventually (gt_mem_nhds (by linarith : P.T < M))] with p h1 h2
    have h3 := (R p.1).T_pos
    have h2 : (R p.1).T < M := h2
    exact ⟨mul_nonneg h3.le h1.1, (mul_le_of_le_one_right h3.le h1.2).trans h2.le⟩
  have hPt : P.T * t ∈ Icc 0 M :=
    ⟨mul_nonneg P.T_pos.le ht.1, by nlinarith [ht.2, P.T_pos]⟩
  have hYt : Tendsto (fun p : ℕ × ℝ => Ys p.1 ((R p.1).T * p.2)) l (𝓝 (Y (P.T * t))) :=
    tendsto_comp_of_locally_uniform_limit_within (F := fun p : ℕ × ℝ => Ys p.1) (f := Y)
      hYc.continuousWithinAt hTt' fun u hu => ⟨_, self_mem_nhdsWithin, hf.eventually (hYu u hu)⟩
  have hz := hxj hf hTt
  have hz0 : Tendsto (fun p : ℕ × ℝ => (R p.1).x 0) l (𝓝 (P.x 0)) := hxj hf tendsto_const_nhds
  have hL : Tendsto (fun p : ℕ × ℝ => fderiv ℝ (Hs p.1) ((R p.1).x ((R p.1).T * p.2))) l
      (𝓝 (fderiv ℝ H (P.x (P.T * t)))) := ba_joint hd1 j1 hf hz
  have hL0 : Tendsto (fun p : ℕ × ℝ => fderiv ℝ (Hs p.1) ((R p.1).x 0)) l
      (𝓝 (fderiv ℝ H (P.x 0))) := ba_joint hd1 j1 hf hz0
  have hn : ∀ s, fderiv ℝ H (P.x s) (P.x s) ≠ 0 := fun s => (hS.2.2 _ (P.trajectory.2 s)).ne'
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  have hcol : Tendsto (fun p : ℕ × ℝ =>
      ![xiFrame1 (Hs p.1) ((R p.1).x 0), xiFrame2 (Hs p.1) ((R p.1).x 0)] j) l
      (𝓝 (![xiFrame1 H (P.x 0), xiFrame2 H (P.x 0)] j)) := by
    fin_cases j
    · exact ba_tendsto_frame ba_continuous_quatQ2 hz0 hL0 (hn 0)
    · exact ba_tendsto_frame ba_continuous_quatQ1 hz0 hL0 (hn 0)
  have hv := (isBoundedBilinearMap_apply.continuous.tendsto (Y (P.T * t), _)).comp
    (hYt.prodMk_nhds hcol)
  exact ba_tendsto_coords hz hL (hn _) hv i

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (P : PeriodicOrbit H) (R : ∀ k, PeriodicOrbit (Hs k))
    (hT : Tendsto (fun k => (R k).T) atTop (𝓝 P.T))
    (hx : TendstoLocallyUniformly (fun k => (R k).x) P.x atTop)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (Ys : ℕ → ℝ → (R4 →L[ℝ] R4)) (hYs : ∀ k, IsLinearizedFlow (Hs k) (R k).x (Ys k)) :
    TendstoUniformlyOn (fun k t i j => linearizedXiPath (Hs k) (R k) (Ys k) t i j)
      (fun t i j => linearizedXiPath H P Y t i j) atTop (Icc 0 1) :=
  tendstoUniformlyOn_linearizedXiPath_aux H hS Hs hSk hconv P R hT hx Y hY Ys hYs

end

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- If periodic orbits of `Hs k` converge, with their periods, to a periodic orbit of `H`, and `Hs k → H` in
`C^∞_loc`, then the linearized flows on `ξ` in the global frame converge uniformly on `[0, 1]`. -/
theorem tendstoUniformlyOn_linearizedXiPath (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (P : PeriodicOrbit H) (R : ∀ k, PeriodicOrbit (Hs k))
    (hT : Tendsto (fun k => (R k).T) atTop (𝓝 P.T))
    (hx : TendstoLocallyUniformly (fun k => (R k).x) P.x atTop)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (Ys : ℕ → ℝ → (R4 →L[ℝ] R4)) (hYs : ∀ k, IsLinearizedFlow (Hs k) (R k).x (Ys k)) :
    TendstoUniformlyOn (fun k t i j => linearizedXiPath (Hs k) (R k) (Ys k) t i j)
      (fun t i j => linearizedXiPath H P Y t i j) atTop (Icc 0 1) := by
  first
  | exact _root_.solution H hS Hs hSk hconv P R hT hx Y hY Ys hYs
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
