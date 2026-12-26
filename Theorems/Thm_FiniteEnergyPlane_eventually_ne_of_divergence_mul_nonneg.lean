import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem nsc_two_le : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.2 le_top

/-- `(∂ₜh, -∂ₛh)` -/
private noncomputable def nscY (h : ℂ → ℝ) (z : ℂ) : ℂ := ⟨dt h z, -ds h z⟩

/-- the divergence -/
private noncomputable def nscDiv (X : ℂ → ℂ) (z : ℂ) : ℝ := (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im

private theorem nscY_eq (h : ℂ → ℝ) :
    nscY h = fun z => dt h z • (1 : ℂ) + (-ds h z) • Complex.I := by
  funext z; apply Complex.ext <;> simp [nscY]

private theorem nscY_contDiff {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (nscY h) := by
  have h1 : ∀ w : ℂ, ContDiff ℝ ∞ fun z => fderiv ℝ h z w := fun w =>
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [nscY_eq]
  exact ((h1 _).smul contDiff_const).add ((h1 _).neg.smul contDiff_const)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem nsc_decomp (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = ⟨(A 1).re * w.re + (A Complex.I).re * w.im, (A 1).im * w.re + (A Complex.I).im * w.im⟩ := by
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  apply Complex.ext <;> simp <;> ring

private theorem nsc_decompR (A : ℂ →L[ℝ] ℝ) (w : ℂ) : A w = A 1 * w.re + A Complex.I * w.im := by
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

/-- the field `(∂ₜh, -∂ₛh)` is divergence free -/
private theorem nscY_div {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (z : ℂ) : nscDiv (nscY h) z = 0 := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ h) z :=
    (hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have h1 : ∀ w : ℂ, HasFDerivAt (fun z => fderiv ℝ h z w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ h) z)) z := fun w =>
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z h2.hasFDerivAt
  have h3 : HasFDerivAt (nscY h) (((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp
      (fderiv ℝ (fderiv ℝ h) z)).smulRight (1 : ℂ) + (-((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp
      (fderiv ℝ (fderiv ℝ h) z))).smulRight Complex.I) z := by
    rw [nscY_eq]
    exact ((h1 Complex.I).smul_const (1 : ℂ)).add ((h1 1).neg.smul_const Complex.I)
  have hsym := (hh.contDiffAt (x := z)).isSymmSndFDerivAt nsc_two_le 1 Complex.I
  rw [nscDiv, h3.fderiv]
  simp [hsym]

private theorem nsc_wedge_deriv {G : ℂ → ℂ} (hG : Differentiable ℝ G) {z ξ : ℝ → ℂ} {t : ℝ} {ζ : ℂ}
    (hz : HasDerivAt z (G (z t)) t) (hξ : HasDerivAt ξ (fderiv ℝ G (z t) (ξ t) + ζ) t) :
    HasDerivAt (fun t => (G (z t)).re * (ξ t).im - (G (z t)).im * (ξ t).re)
      (nscDiv G (z t) * ((G (z t)).re * (ξ t).im - (G (z t)).im * (ξ t).re) +
        ((G (z t)).re * ζ.im - (G (z t)).im * ζ.re)) t := by
  have hGz : HasDerivAt (fun t => G (z t)) (fderiv ℝ G (z t) (G (z t))) t :=
    (hG (z t)).hasFDerivAt.comp_hasDerivAt t hz
  have r1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hGz
  have r2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hGz
  have r3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hξ
  have r4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hξ
  refine ((r1.mul r4).sub (r2.mul r3)).congr_deriv ?_
  have e1 := nsc_decomp (fderiv ℝ G (z t)) (G (z t))
  have e2 := nsc_decomp (fderiv ℝ G (z t)) (ξ t)
  have a1 := congrArg Complex.re e1
  have a2 := congrArg Complex.im e1
  have a3 := congrArg Complex.re e2
  have a4 := congrArg Complex.im e2
  simp only at a1 a2 a3 a4
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply, Complex.add_re,
    Complex.add_im, a1, a2, a3, a4, nscDiv]
  ring

/-- the derivative in the parameter solves the linearized equation -/
private theorem nsc_param_deriv {X Y : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ ∞ F) {a₀ : ℝ}
    (hFd : ∀ᶠ a in 𝓝 a₀, ∀ t, HasDerivAt (fun t => F (a, t)) (X (F (a, t)) + a • Y (F (a, t))) t)
    (t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ F (a₀, t) (1, 0))
      (fderiv ℝ (fun z => X z + a₀ • Y z) (F (a₀, t)) (fderiv ℝ F (a₀, t) (1, 0)) + Y (F (a₀, t))) t := by
  have hFD : Differentiable ℝ F := hF.differentiable (by simp)
  have hXD : Differentiable ℝ X := hX.differentiable (by simp)
  have hYD : Differentiable ℝ Y := hY.differentiable (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ F) (a₀, t) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
  have h1 : ∀ w : ℝ × ℝ, HasFDerivAt (fun q => fderiv ℝ F q w)
      ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ F) (a₀, t))) (a₀, t) := fun w =>
    (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp _ h2.hasFDerivAt
  have hin : HasDerivAt (fun t : ℝ => (a₀, t)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t a₀).prodMk (hasDerivAt_id' t)
  have h3 := (h1 (1, 0)).comp_hasDerivAt t hin
  have hsym := (hF.contDiffAt (x := (a₀, t))).isSymmSndFDerivAt nsc_two_le (0, 1) (1, 0)
  have hev : (fun q : ℝ × ℝ => fderiv ℝ F q (0, 1)) =ᶠ[𝓝 (a₀, t)]
      fun q => X (F q) + q.1 • Y (F q) := by
    filter_upwards [(continuous_fst.tendsto (a₀, t)).eventually hFd] with q hq
    have h4 : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
    exact ((hFD q).hasFDerivAt.comp_hasDerivAt q.2 h4).unique (hq q.2)
  have h5 : HasFDerivAt (fun q : ℝ × ℝ => X (F q) + q.1 • Y (F q))
      ((fderiv ℝ X (F (a₀, t))).comp (fderiv ℝ F (a₀, t)) +
        (a₀ • (fderiv ℝ Y (F (a₀, t))).comp (fderiv ℝ F (a₀, t)) +
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Y (F (a₀, t))))) (a₀, t) :=
    ((hXD _).hasFDerivAt.comp _ (hFD _).hasFDerivAt).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (a₀, t))).smul
        ((hYD _).hasFDerivAt.comp _ (hFD _).hasFDerivAt))
  have h6 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℂ => A (1, 0))
    ((h1 (0, 1)).unique (h5.congr_of_eventuallyEq hev))
  have h7 : HasFDerivAt (fun z => X z + a₀ • Y z)
      (fderiv ℝ X (F (a₀, t)) + a₀ • fderiv ℝ Y (F (a₀, t))) (F (a₀, t)) :=
    (hXD _).hasFDerivAt.add ((hYD _).hasFDerivAt.const_smul a₀)
  refine h3.congr_deriv ?_
  rw [h7.fderiv]
  have h8 : ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).comp
      (fderiv ℝ (fderiv ℝ F) (a₀, t))) (0, 1) = fderiv ℝ (fderiv ℝ F) (a₀, t) (0, 1) (1, 0) := rfl
  have h9 : ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).comp
      (fderiv ℝ (fderiv ℝ F) (a₀, t))) (1, 0) = fderiv ℝ (fderiv ℝ F) (a₀, t) (1, 0) (0, 1) := rfl
  rw [h8, hsym, ← h9]
  refine h6.trans ?_
  simp
  ring

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The variation of the end point in the parameter is transverse to the field. -/
private theorem nsc_var {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hpos : ∀ z, 0 ≤ nscDiv X z * h z) (a₀ : ℝ) {z ξ : ℝ → ℂ}
    (hz : ∀ t, HasDerivAt z (X (z t) + a₀ • nscY h (z t)) t)
    (hξ : ∀ t, HasDerivAt ξ (fderiv ℝ (fun z => X z + a₀ • nscY h z) (z t) (ξ t) + nscY h (z t)) t)
    (hξ0 : ξ 0 = 0) (h0 : h (z 0) = 0) {T : ℝ} (hT : 0 < T) (hhT : h (z T) = 0)
    (hne : ∃ s ∈ Icc 0 T, nscDiv X (z s) * h (z s) ≠ 0) :
    (X (z T) + a₀ • nscY h (z T)).re * (ξ T).im - (X (z T) + a₀ • nscY h (z T)).im * (ξ T).re ≠ 0 := by
  intro hcon
  have hY := nscY_contDiff hh
  have hXD : Differentiable ℝ X := hX.differentiable (by simp)
  have hYD : Differentiable ℝ (nscY h) := hY.differentiable (by simp)
  have hhD : Differentiable ℝ h := hh.differentiable (by simp)
  have hGD : Differentiable ℝ (fun z => X z + a₀ • nscY h z) := hXD.add (hYD.const_smul a₀)
  have hdiv : ∀ x, nscDiv (fun z => X z + a₀ • nscY h z) x = nscDiv X x := by
    intro x
    have h7 : HasFDerivAt (fun z => X z + a₀ • nscY h z)
        (fderiv ℝ X x + a₀ • fderiv ℝ (nscY h) x) x :=
      (hXD _).hasFDerivAt.add ((hYD _).hasFDerivAt.const_smul a₀)
    have h8 := nscY_div hh x
    rw [nscDiv] at h8
    rw [nscDiv, h7.fderiv, nscDiv]
    simp
    linear_combination a₀ * h8
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hdc : Continuous (nscDiv X) := by
    have := hX.continuous_fderiv (by simp)
    unfold nscDiv
    exact (Complex.continuous_re.comp (this.clm_apply continuous_const)).add
      (Complex.continuous_im.comp (this.clm_apply continuous_const))
  set g : ℝ → ℝ := fun t => nscDiv X (z t) with hg
  have hgc : Continuous g := hdc.comp hzc
  set P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s with hP
  have hPd : ∀ t, HasDerivAt P (g t) t := fun t => (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set q : ℝ → ℝ := fun t => ((X (z t) + a₀ • nscY h (z t)).re * (ξ t).im -
    (X (z t) + a₀ • nscY h (z t)).im * (ξ t).re) + h (z t) with hq
  have hqd : ∀ t, HasDerivAt q (g t * (q t - h (z t))) t := by
    intro t
    have w1 := nsc_wedge_deriv hGD (hz t) (hξ t)
    have w2 := (hhD (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
    refine (w1.add w2).congr_deriv ?_
    rw [hdiv, nsc_decompR (fderiv ℝ h (z t))]
    simp only [hq, hg, nscY, ds, dt, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  have hmd : ∀ t, HasDerivAt (fun t => Real.exp (-P t) * q t)
      (-(Real.exp (-P t) * (nscDiv X (z t) * h (z t)))) t := by
    intro t
    have h1 : HasDerivAt (fun t => -P t) (-(g t)) t := (hPd t).neg
    refine (h1.exp.mul (hqd t)).congr_deriv ?_
    simp only [hg]
    ring
  have hq0 : q 0 = 0 := by simp [hq, hξ0, h0]
  have hqT : q T = 0 := by simp only [hq]; rw [hcon, hhT, add_zero]
  have hanti : AntitoneOn (fun t => Real.exp (-P t) * q t) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hmd t).continuousAt.continuousWithinAt)
      (fun t _ => (hmd t).differentiableAt.differentiableWithinAt) fun t _ => ?_
    rw [(hmd t).deriv]
    have := mul_nonneg (Real.exp_pos (-P t)).le (hpos (z t))
    linarith
  have hzero : ∀ t ∈ Icc 0 T, Real.exp (-P t) * q t = 0 := by
    intro t ht
    have h1 := hanti ⟨le_rfl, hT.le⟩ ht ht.1
    have h2 := hanti ht ⟨hT.le, le_rfl⟩ ht.2
    simp only [hq0, hqT, mul_zero] at h1 h2
    exact le_antisymm h1 h2
  have hIoo : ∀ t ∈ Ioo 0 T, nscDiv X (z t) * h (z t) = 0 := by
    intro t ht
    have h1 : (fun t => Real.exp (-P t) * q t) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hzero s hs
    have h2 := (hmd t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h1)
    have h3 : Real.exp (-P t) * (nscDiv X (z t) * h (z t)) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left (Real.exp_pos _).ne'
  obtain ⟨s, hs, hsne⟩ := hne
  refine hsne ?_
  have hcl : IsClosed {t | nscDiv X (z t) * h (z t) = 0} :=
    isClosed_eq (hgc.mul (hhD.continuous.comp hzc)) continuous_const
  have : s ∈ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact hs
  exact closure_minimal hIoo hcl this

/-- Hitting times of a point by a family of solutions with a common starting point are isolated. -/
private theorem eventually_ne_of_divergence_mul_nonneg_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (h : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ z, 0 ≤ nscDiv X z * h z)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (a₀ : ℝ)
    (hFd : ∀ᶠ a in 𝓝 a₀, ∀ t, HasDerivAt (fun t => F (a, t))
      (X (F (a, t)) + a • nscY h (F (a, t))) t)
    (x : ℂ) (hF0 : ∀ a, F (a, 0) = x) (hx : h x = 0) (T : ℝ) (hT : 0 < T) (hhT : h (F (a₀, T)) = 0)
    (hXT : X (F (a₀, T)) + a₀ • nscY h (F (a₀, T)) ≠ 0)
    (hne : ∃ s ∈ Icc 0 T, nscDiv X (F (a₀, s)) * h (F (a₀, s)) ≠ 0) :
    ∀ᶠ q in 𝓝[≠] (a₀, T), F q ≠ F (a₀, T) := by
  have hFD : Differentiable ℝ F := hF.differentiable (by simp)
  have hz : ∀ t, HasDerivAt (fun t => F (a₀, t)) (X (F (a₀, t)) + a₀ • nscY h (F (a₀, t))) t :=
    hFd.self_of_nhds
  have hξ := nsc_param_deriv hX (nscY_contDiff hh) hF hFd
  have hξ0 : fderiv ℝ F (a₀, 0) (1, 0) = 0 := by
    have h1 : HasDerivAt (fun a : ℝ => (a, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) a₀ :=
      (hasDerivAt_id' a₀).prodMk (hasDerivAt_const a₀ 0)
    have h2 := (hFD (a₀, 0)).hasFDerivAt.comp_hasDerivAt a₀ h1
    have h3 : (F ∘ fun a : ℝ => (a, (0 : ℝ))) = fun _ => x := funext hF0
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const a₀ x)
  have hw := nsc_var hX hh hpos a₀ hz hξ hξ0 (by rw [hF0]; exact hx) hT hhT hne
  have ht : fderiv ℝ F (a₀, T) (0, 1) = X (F (a₀, T)) + a₀ • nscY h (F (a₀, T)) := by
    have h4 : HasDerivAt (fun s : ℝ => (a₀, s)) ((0 : ℝ), (1 : ℝ)) T :=
      (hasDerivAt_const T a₀).prodMk (hasDerivAt_id' T)
    exact ((hFD (a₀, T)).hasFDerivAt.comp_hasDerivAt T h4).unique (hz T)
  set η := X (F (a₀, T)) + a₀ • nscY h (F (a₀, T)) with hη
  set ζ := fderiv ℝ F (a₀, T) (1, 0) with hζ
  refine (hFD (a₀, T)).hasFDerivAt.eventually_ne ?_
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ F (a₀, T) : ℝ × ℝ →ₗ[ℝ] ℂ)
    (LinearMap.ker_eq_bot'.2 fun v hv => by
      have h1 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
        apply Prod.ext <;> simp
      have h2 : fderiv ℝ F (a₀, T) v = v.1 • ζ + v.2 • η := by
        conv_lhs => rw [h1, map_add, map_smul, map_smul, ht]
      have h3 : v.1 • ζ + v.2 • η = 0 := h2.symm.trans hv
      have r := congrArg Complex.re h3
      have i := congrArg Complex.im h3
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Complex.zero_re, Complex.zero_im] at r i
      have h4 : v.1 * (η.re * ζ.im - η.im * ζ.re) = 0 := by
        linear_combination η.re * i - η.im * r
      have h5 : v.1 = 0 := (mul_eq_zero.1 h4).resolve_right hw
      have h6 : v.2 = 0 := by
        rw [h5, zero_smul, zero_add] at h3
        exact (smul_eq_zero.1 h3).resolve_right hXT
      exact Prod.ext h5 h6)
  exact ⟨K, hK⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (h : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ z, 0 ≤ ((fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) * h z)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (a₀ : ℝ)
    (hFd : ∀ᶠ a in 𝓝 a₀, ∀ t, HasDerivAt (fun t => F (a, t))
      (X (F (a, t)) + a • (⟨dt h (F (a, t)), -ds h (F (a, t))⟩ : ℂ)) t)
    (x : ℂ) (hF0 : ∀ a, F (a, 0) = x) (hx : h x = 0) (T : ℝ) (hT : 0 < T) (hhT : h (F (a₀, T)) = 0)
    (hXT : X (F (a₀, T)) + a₀ • (⟨dt h (F (a₀, T)), -ds h (F (a₀, T))⟩ : ℂ) ≠ 0)
    (hne : ∃ s ∈ Icc 0 T, ((fderiv ℝ X (F (a₀, s)) 1).re + (fderiv ℝ X (F (a₀, s)) Complex.I).im) * h (F (a₀, s)) ≠ 0) :
    ∀ᶠ q in 𝓝[≠] (a₀, T), F q ≠ F (a₀, T) :=
  eventually_ne_of_divergence_mul_nonneg_aux X hX h hh hpos F hF a₀ hFd x hF0 hx T hT hhT hXT hne

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Hitting times are isolated in a one-parameter family of planar fields. Let `X` be a smooth vector field on `ℂ` and `h` a
smooth function with `div X · h ≥ 0`. For parameters `a` near `a₀` let `t ↦ F(a, t)` be the solution of `z' = X(z) + a (∂ₜh, -∂ₛh)(z)` with
`F(a, 0) = x`, jointly smooth in `(a, t)`. Suppose that `h` vanishes at `x` and at `y = F(a₀, T)`, `T > 0`, that the field with parameter `a₀`
does not vanish at `y`, and that `div X · h ≠ 0` at some point of the solution for `a₀` on `[0, T]`. Then `F(a, t) ≠ y` for all `(a, t) ≠ (a₀, T)`
close to `(a₀, T)`. -/
theorem eventually_ne_of_divergence_mul_nonneg (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (h : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ z, 0 ≤ ((fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) * h z)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (a₀ : ℝ)
    (hFd : ∀ᶠ a in 𝓝 a₀, ∀ t, HasDerivAt (fun t => F (a, t))
      (X (F (a, t)) + a • (⟨dt h (F (a, t)), -ds h (F (a, t))⟩ : ℂ)) t)
    (x : ℂ) (hF0 : ∀ a, F (a, 0) = x) (hx : h x = 0) (T : ℝ) (hT : 0 < T) (hhT : h (F (a₀, T)) = 0)
    (hXT : X (F (a₀, T)) + a₀ • (⟨dt h (F (a₀, T)), -ds h (F (a₀, T))⟩ : ℂ) ≠ 0)
    (hne : ∃ s ∈ Icc 0 T, ((fderiv ℝ X (F (a₀, s)) 1).re + (fderiv ℝ X (F (a₀, s)) Complex.I).im) * h (F (a₀, s)) ≠ 0) :
    ∀ᶠ q in 𝓝[≠] (a₀, T), F q ≠ F (a₀, T) := by
  first
  | exact _root_.solution X hX h hh hpos F hF a₀ hFd x hF0 hx T hT hhT hXT hne
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
