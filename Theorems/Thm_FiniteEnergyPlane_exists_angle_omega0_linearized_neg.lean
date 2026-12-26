import Definitions.Def_FiniteEnergyPlane_Compactness
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Theorems.Thm_HryniewiczCriterion_omega0_frame_decomp
import Theorems.Thm_FiniteEnergyPlane_eq_mul_exp_integral_div_of_hasDerivAt
import Theorems.Thm_AsymptoticOperator_linearODE_existsUnique
import Theorems.Thm_FiniteEnergyPlane_exists_ode_sub_const_add_two_pi

section




namespace FiniteEnergyPlane

section TNBA

open Set Filter Topology
open scoped ContDiff NNReal Real

/-- If one solution of `α' = g(s, α)` gains more than `2π` over a period, there is a smooth solution of
`α' = g(s, α) - b`, for some `b > 0`, that gains exactly `2π`. -/
private theorem tnba_main (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (h1 : ∀ s a, g (s + 1, a) = g (s, a)) (h2 : ∀ s a, g (s, a + 2 * π) = g (s, a))
    (α₀ : ℝ → ℝ) (hα₀ : ∀ s, HasDerivAt α₀ (g (s, α₀ s)) s) (hgain : 2 * π < α₀ 1 - α₀ 0) :
    ∃ (b : ℝ) (α : ℝ → ℝ), 0 < b ∧ ContDiff ℝ ∞ α ∧ (∀ s, HasDerivAt α (g (s, α s) - b) s) ∧
      ∀ s, α (s + 1) = α s + 2 * π := by
  exact exists_ode_sub_const_add_two_pi g hg h1 h2 α₀ hα₀ hgain


end TNBA

section TNBB

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

open HryniewiczCriterion (R4)

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def tnbW : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  let p : Fin (2 * (1 + 1)) → (V 1 →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj k
  (p 0).smulRight (p 1) - (p 1).smulRight (p 0) + (p 2).smulRight (p 3) - (p 3).smulRight (p 2)

private theorem tnb_omega (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold omega0 dot
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem tnbW_apply (u v : V 1) : tnbW u v = omega0 u v := by
  rw [tnb_omega]; simp [tnbW]

private theorem tnbW_anti (u v : V 1) : tnbW u v = -tnbW v u := by
  rw [tnbW_apply, tnbW_apply, tnb_omega, tnb_omega]; ring

private theorem tnbW_self (u : V 1) : tnbW u u = 0 := by have := tnbW_anti u u; linarith

private theorem tnb_clm_apply (L : V 1 →L[ℝ] ℝ) (v : V 1) : L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V 1) = v k • Pi.single k 1 by rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

/-- `ω₀(X_H, v) = -dH(v)`. -/
private theorem tnbW_ham (H : V 1 → ℝ) (y v : V 1) : tnbW (hamVF H y) v = -fderiv ℝ H y v := by
  rw [tnbW_apply, tnb_omega, tnb_clm_apply]
  change _ = -∑ k : Fin 4, (v : Fin 4 → ℝ) k * fderiv ℝ H y (Pi.single k 1)
  rw [Fin.sum_univ_four]
  simp [hamVF, grad, j0]
  ring

private theorem tnb_ham_smooth (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamVF H) := by
  have h : ∀ k : Fin (2 * (1 + 1)), ContDiff ℝ ∞ fun x => fderiv ℝ H x (Pi.single k 1) := fun k =>
    (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine contDiff_pi.2 fun k => ?_
  unfold hamVF j0 grad
  split_ifs
  · exact (h _).neg
  · exact h _

/-- `DX_H` is infinitesimally symplectic. -/
private theorem tnbW_dham (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (y u v : V 1) :
    tnbW (fderiv ℝ (hamVF H) y u) v + tnbW u (fderiv ℝ (hamVF H) y v) = 0 := by
  have hX := ((tnb_ham_smooth H hH).differentiable (by simp) y).hasFDerivAt
  have hF := ((hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have key : ∀ u v, tnbW (fderiv ℝ (hamVF H) y u) v = -fderiv ℝ (fderiv ℝ H) y u v := by
    intro u v
    have h1 := (tnbW.hasFDerivAt.comp y hX).clm_apply (hasFDerivAt_const v y)
    have h2 := (hF.clm_apply (hasFDerivAt_const v y)).neg
    have e : (fun y => (tnbW ∘ hamVF H) y v) = fun y => -fderiv ℝ H y v :=
      funext fun y => tnbW_ham H y v
    rw [e] at h1
    simpa using congrArg (fun L => L u) (h1.unique h2)
  have hs : fderiv ℝ (fderiv ℝ H) y u v = fderiv ℝ (fderiv ℝ H) y v u :=
    (hH.contDiffAt.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq u v
  rw [tnbW_anti u, key, key, hs]; ring

/-- The global frame of `ξ`. -/
private noncomputable def tnbE1 (H : V 1 → ℝ) (y : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y))

/-- The global frame of `ξ`. -/
private noncomputable def tnbE2 (H : V 1 → ℝ) (y : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y))

private theorem tnb_xiCoordC (H : V 1 → ℝ) (y v : V 1) :
    xiCoordC H y v = ⟨tnbW v (tnbE2 H y), tnbW (tnbE1 H y) v⟩ := by
  rw [tnbW_apply, tnbW_apply, tnb_omega, tnb_omega]; rfl

private theorem tnb_liouville (x v : V 1) : liouville x v = tnbW x v / 2 := by rw [tnbW_apply]; rfl

private theorem tnb_frame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V 1) (hy : H y = 1) :
    fderiv ℝ H y (tnbE1 H y) = 0 ∧ fderiv ℝ H y (tnbE2 H y) = 0 ∧
      tnbW (tnbE1 H y) (tnbE2 H y) = 1 ∧ tnbW y (tnbE1 H y) = 0 ∧ tnbW y (tnbE2 H y) = 0 ∧
      ContDiffAt ℝ ∞ (tnbE1 H) y ∧ ContDiffAt ℝ ∞ (tnbE2 H) y := by
  obtain ⟨h1, h2, h3⟩ := xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1
  have hpos := hH.2.2 y hy
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c⟩ := h3 y hpos
  have hop : {y : V 1 | 0 < fderiv ℝ H y y} ∈ 𝓝 y :=
    (isOpen_lt continuous_const ((hH.1.continuous_fderiv (by simp)).clm_apply
      continuous_id)).mem_nhds hpos
  rw [tnb_liouville] at a1 b1
  exact ⟨a2, b2, by rw [tnbW_apply]; exact c, by
      have h : tnbW y (tnbE1 H y) / 2 = 0 := a1
      linarith, by
      have h : tnbW y (tnbE2 H y) / 2 = 0 := b1
      linarith,
    h1.contDiffAt hop, h2.contDiffAt hop⟩

/-- A tangent vector of `S` in the frame `E₁, E₂, X_H`. -/
private theorem tnb_decomp (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V 1) (hy : H y = 1)
    (v : V 1) (hv : fderiv ℝ H y v = 0) :
    v = tnbW v (tnbE2 H y) • tnbE1 H y + tnbW (tnbE1 H y) v • tnbE2 H y +
      (tnbW y v / fderiv ℝ H y y) • hamVF H y := by
  obtain ⟨a1, a2, a3, a4, a5, -, -⟩ := tnb_frame H hH y hy
  have hpos := hH.2.2 y hy
  have hW : ∀ u v : V 1, HryniewiczCriterion.omega0 (toR4 u) (toR4 v) = tnbW u v := fun u v => by
    rw [tnbW_apply, tnb_omega]; rfl
  have x1 : ∀ v, tnbW (hamVF H y) v = -fderiv ℝ H y v := tnbW_ham H y
  have x2 : ∀ v, tnbW v (hamVF H y) = fderiv ℝ H y v := fun v => by rw [tnbW_anti, x1, neg_neg]
  have h := HryniewiczCriterion.omega0_frame_decomp (toR4 y) (toR4 (hamVF H y)) (toR4 (tnbE1 H y))
    (toR4 (tnbE2 H y)) (fderiv ℝ H y y) (by rw [hW, x2]) hpos.ne' (by rw [hW, a3])
    (by rw [hW, tnbW_anti, a4, neg_zero]) (by rw [hW, x2, a1])
    (by rw [hW, tnbW_anti, a5, neg_zero]) (by rw [hW, x2, a2]) (toR4 v)
  rw [hW, hW, hW, hW, x2, hv, zero_div, zero_smul, zero_add] at h
  have h' := congrArg ofR4 h
  refine h'.trans ?_
  change (tnbW y v / fderiv ℝ H y y) • hamVF H y + tnbW v (tnbE2 H y) • tnbE1 H y +
    tnbW (tnbE1 H y) v • tnbE2 H y = _
  abel


end TNBB

section TNBB2

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

private theorem tnb_W_smooth {u v : ℝ → V 1} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun s => tnbW (u s) (v s) :=
  (tnbW.contDiff.comp hu).clm_apply hv

private theorem tnb_W_deriv {u v : ℝ → V 1} {u' v' : V 1} {s : ℝ} (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s => tnbW (u s) (v s)) (tnbW u' (v s) + tnbW (u s) v') s :=
  (tnbW.hasFDerivAt.comp_hasDerivAt s hu).clm_apply hv

private theorem tnb_polar_aux {z : ℂ} {r θ : ℝ} (h : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    z.re = r * Real.cos θ ∧ z.im = r * Real.sin θ := by
  rw [h, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- The angular speed function of the linearized flow in the global frame of `ξ`. -/
private theorem tnbb_speed (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (T : ℝ) (y : ℝ → V 1)
    (hyS : ∀ s, H (y s) = 1) (hyC : ContDiff ℝ ∞ y) (hy : ∀ s, HasDerivAt y (T • hamVF H (y s)) s)
    (hper : ∀ s, y (s + 1) = y s) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s a, g (s + 1, a) = g (s, a)) ∧
      (∀ s a, g (s, a + 2 * π) = g (s, a)) ∧
      ∀ (w : ℝ → V 1), Differentiable ℝ w → (∀ s, fderiv ℝ H (y s) (w s) = 0) →
        ∀ (α α' : ℝ → ℝ), (∀ s, HasDerivAt α (α' s) s) →
        (∀ s, xiCoordC H (y s) (w s) =
          (‖xiCoordC H (y s) (w s)‖ : ℂ) * Complex.exp ((α s : ℂ) * Complex.I)) →
        ∀ s, tnbW (w s) (deriv w s - T • fderiv ℝ (hamVF H) (y s) (w s)) =
          ‖xiCoordC H (y s) (w s)‖ ^ 2 * (α' s - g (s, α s)) := by
  have hfr := fun s => tnb_frame H hH (y s) (hyS s)
  let F1 : ℝ → V 1 := fun s => tnbE1 H (y s)
  let F2 : ℝ → V 1 := fun s => tnbE2 H (y s)
  let X : ℝ → V 1 := fun s => hamVF H (y s)
  let DX : ℝ → V 1 →L[ℝ] V 1 := fun s => fderiv ℝ (hamVF H) (y s)
  have hXs := tnb_ham_smooth H hH.1
  have hF1 : ContDiff ℝ ∞ F1 := contDiff_iff_contDiffAt.2 fun s =>
    (hfr s).2.2.2.2.2.1.comp s hyC.contDiffAt
  have hF2 : ContDiff ℝ ∞ F2 := contDiff_iff_contDiffAt.2 fun s =>
    (hfr s).2.2.2.2.2.2.comp s hyC.contDiffAt
  have hDX : ContDiff ℝ ∞ DX := (hXs.fderiv_right (m := ∞) (by simp)).comp hyC
  have hX : ∀ s, HasDerivAt X (T • DX s (X s)) s := fun s => by
    have := ((hXs.differentiable (by simp) (y s)).hasFDerivAt).comp_hasDerivAt s (hy s)
    rw [map_smul] at this
    exact this
  let D1 : ℝ → V 1 := fun s => deriv F1 s - T • DX s (F1 s)
  let D2 : ℝ → V 1 := fun s => deriv F2 s - T • DX s (F2 s)
  have hder : ∀ {f : ℝ → V 1}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (deriv f) := fun hf =>
    (contDiff_infty_iff_deriv.1 hf).2
  have hD1 : ContDiff ℝ ∞ D1 := (hder hF1).sub ((hDX.clm_apply hF1).const_smul T)
  have hD2 : ContDiff ℝ ∞ D2 := (hder hF2).sub ((hDX.clm_apply hF2).const_smul T)
  have hd1 : ∀ s, HasDerivAt F1 (deriv F1 s) s := fun s =>
    (hF1.differentiable (by simp) s).hasDerivAt
  have hd2 : ∀ s, HasDerivAt F2 (deriv F2 s) s := fun s =>
    (hF2.differentiable (by simp) s).hasDerivAt
  have x1 : ∀ s v, tnbW (X s) v = -fderiv ℝ H (y s) v := fun s v => tnbW_ham H (y s) v
  have x2 : ∀ s v, tnbW v (X s) = fderiv ℝ H (y s) v := fun s v => by
    rw [tnbW_anti, x1, neg_neg]
  -- `ω₀(X, D_i) = 0`
  have hXD : ∀ (F : ℝ → V 1), (∀ s, HasDerivAt F (deriv F s) s) →
      (∀ s, fderiv ℝ H (y s) (F s) = 0) → ∀ s, tnbW (X s) (deriv F s - T • DX s (F s)) = 0 := by
    intro F hF h0 s
    have h1 := tnb_W_deriv (hX s) (hF s)
    have h2 : (fun s => tnbW (X s) (F s)) = fun _ => 0 := funext fun s => by rw [x1, h0, neg_zero]
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const s (0 : ℝ))
    have h4 := tnbW_dham H hH.1 (y s) (X s) (F s)
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub] at h3 ⊢
    change tnbW (DX s (X s)) (F s) + tnbW (X s) (DX s (F s)) = 0 at h4
    linear_combination h3 - T * h4
  have hXD1 := hXD F1 hd1 fun s => (hfr s).1
  have hXD2 := hXD F2 hd2 fun s => (hfr s).2.1
  have hper1 : ∀ s, F1 (s + 1) = F1 s := fun s => by simp only [F1, hper]
  have hper2 : ∀ s, F2 (s + 1) = F2 s := fun s => by simp only [F2, hper]
  have hdper : ∀ {f : ℝ → V 1}, (∀ s, f (s + 1) = f s) → ∀ s, deriv f (s + 1) = deriv f s := by
    intro f hf s
    have := deriv_comp_add_const f 1 s
    rw [← this]; congr 1; exact funext hf
  have hDp1 : ∀ s, D1 (s + 1) = D1 s := fun s => by simp only [D1, DX, hdper hper1, hper1, hper]
  have hDp2 : ∀ s, D2 (s + 1) = D2 s := fun s => by simp only [D2, DX, hdper hper2, hper2, hper]
  let g : ℝ × ℝ → ℝ := fun p => -(Real.cos p.2 ^ 2 * tnbW (F1 p.1) (D1 p.1) +
    Real.cos p.2 * Real.sin p.2 * (tnbW (F1 p.1) (D2 p.1) + tnbW (F2 p.1) (D1 p.1)) +
    Real.sin p.2 ^ 2 * tnbW (F2 p.1) (D2 p.1))
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
    have q11 := (tnb_W_smooth hF1 hD1).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have q12 := (tnb_W_smooth hF1 hD2).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have q21 := (tnb_W_smooth hF2 hD1).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have q22 := (tnb_W_smooth hF2 hD2).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact ((((hc.pow 2).mul q11).add ((hc.mul hs).mul (q12.add q21))).add
      ((hs.pow 2).mul q22)).neg
  · intro s a; simp only [g, hper1, hper2, hDp1, hDp2]
  · intro s a; simp only [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro w hw hwT α α' hα hpol s
    set ρ := ‖xiCoordC H (y s) (w s)‖ with hρ
    have hwd := fun s => (hw s).hasDerivAt
    let a : ℝ → ℝ := fun s => tnbW (w s) (F2 s)
    let b : ℝ → ℝ := fun s => tnbW (F1 s) (w s)
    let k : ℝ → ℝ := fun s => tnbW (y s) (w s) / fderiv ℝ H (y s) (y s)
    have hab : ∀ s, a s = ‖xiCoordC H (y s) (w s)‖ * Real.cos (α s) ∧
        b s = ‖xiCoordC H (y s) (w s)‖ * Real.sin (α s) := by
      intro s
      have h := tnb_polar_aux (hpol s)
      rw [tnb_xiCoordC] at h
      rw [tnb_xiCoordC]
      exact h
    have hdec : ∀ s, w s = a s • F1 s + b s • F2 s + k s • X s := fun s =>
      tnb_decomp H hH (y s) (hyS s) (w s) (hwT s)
    have ha := tnb_W_deriv (hwd s) (hd2 s)
    have hb := tnb_W_deriv (hd1 s) (hwd s)
    set a' := tnbW (deriv w s) (F2 s) + tnbW (w s) (deriv F2 s)
    set b' := tnbW (deriv F1 s) (w s) + tnbW (F1 s) (deriv w s)
    have hkd : DifferentiableAt ℝ k s := by
      have h1 := (tnb_W_deriv (hy s) (hwd s)).differentiableAt
      have h2 : DifferentiableAt ℝ (fun s => fderiv ℝ H (y s) (y s)) s :=
        (((hH.1.fderiv_right (m := ∞) (by simp)).comp hyC).clm_apply hyC).differentiable
          (by simp) s
      exact h1.div h2 (hH.2.2 _ (hyS s)).ne'
    set k' := deriv k s
    have hk : HasDerivAt k k' s := hkd.hasDerivAt
    have hw' : deriv w s = (a s • deriv F1 s + a' • F1 s) + (b s • deriv F2 s + b' • F2 s) +
        (k s • (T • DX s (X s)) + k' • X s) := by
      have h := ((HasDerivAt.smul (f := F1) ha (hd1 s)).add (HasDerivAt.smul (f := F2) hb (hd2 s))).add
        (HasDerivAt.smul (f := X) hk (hX s))
      refine (HasDerivAt.congr_of_eventuallyEq h (Eventually.of_forall fun s => ?_)).deriv
      exact hdec s
    have hZ : deriv w s - T • fderiv ℝ (hamVF H) (y s) (w s) =
        a' • F1 s + b' • F2 s + k' • X s + a s • D1 s + b s • D2 s := by
      have e : fderiv ℝ (hamVF H) (y s) (w s) =
          a s • DX s (F1 s) + b s • DX s (F2 s) + k s • DX s (X s) := by
        change DX s (w s) = _
        conv_lhs => rw [hdec s]
        simp only [map_add, map_smul]
      rw [hw', e]
      simp only [D1, D2, smul_sub, smul_add, smul_smul]
      rw [mul_comm T (a s), mul_comm T (b s), mul_comm T (k s)]
      abel
    have f12 : tnbW (F1 s) (F2 s) = 1 := (hfr s).2.2.1
    have f21 : tnbW (F2 s) (F1 s) = -1 := by rw [tnbW_anti, f12]
    have xf1 : tnbW (X s) (F1 s) = 0 := by rw [x1]; simp [F1, (hfr s).1]
    have xf2 : tnbW (X s) (F2 s) = 0 := by rw [x1]; simp [F2, (hfr s).2.1]
    have fx1 : tnbW (F1 s) (X s) = 0 := by rw [tnbW_anti, xf1, neg_zero]
    have fx2 : tnbW (F2 s) (X s) = 0 := by rw [tnbW_anti, xf2, neg_zero]
    have hval : tnbW (w s) (deriv w s - T • fderiv ℝ (hamVF H) (y s) (w s)) =
        a s * b' - b s * a' + a s ^ 2 * tnbW (F1 s) (D1 s) +
          a s * b s * (tnbW (F1 s) (D2 s) + tnbW (F2 s) (D1 s)) +
          b s ^ 2 * tnbW (F2 s) (D2 s) := by
      rw [hZ]
      conv_lhs => rw [hdec s]
      simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, tnbW_self, f12, f21, xf1, xf2, fx1, fx2]
      have e1 : tnbW (X s) (D1 s) = 0 := hXD1 s
      have e2 : tnbW (X s) (D2 s) = 0 := hXD2 s
      rw [e1, e2]; ring
    have hang : a s * b' - b s * a' = ρ ^ 2 * α' s := by
      have h1 : HasDerivAt (fun s => a s * Real.sin (α s) - b s * Real.cos (α s))
          (a' * Real.sin (α s) + a s * (Real.cos (α s) * α' s) -
            (b' * Real.cos (α s) + b s * (-Real.sin (α s) * α' s))) s :=
        (HasDerivAt.mul ha (hα s).sin).sub (HasDerivAt.mul hb (hα s).cos)
      have h2 : (fun s => a s * Real.sin (α s) - b s * Real.cos (α s)) = fun _ => 0 :=
        funext fun s => by rw [(hab s).1, (hab s).2]; ring
      rw [h2] at h1
      have h3 := h1.unique (hasDerivAt_const s (0 : ℝ))
      rw [(hab s).1, (hab s).2] at h3 ⊢
      linear_combination (-ρ) * h3 + ρ ^ 2 * α' s * Real.sin_sq_add_cos_sq (α s)
    rw [hval, hang, (hab s).1, (hab s).2]
    simp only [g]
    ring


end TNBB2

section TNBB3

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

open HryniewiczCriterion (R4 hamiltonianVectorField)

/-- `V 1 → R4` as a continuous linear map. -/
private noncomputable def tnbTo : V 1 →L[ℝ] R4 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

/-- `R4 → V 1` as a continuous linear map. -/
private noncomputable def tnbOf : R4 →L[ℝ] V 1 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

private theorem tnb_hvf (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (x : R4) :
    hamiltonianVectorField (fun z => H (ofR4 z)) x = toR4 (hamVF H (ofR4 x)) := by
  have hf : ∀ v : R4, fderiv ℝ (fun z : R4 => H (ofR4 z)) x v = fderiv ℝ H (ofR4 x) (ofR4 v) := by
    intro v
    have h1 : HasFDerivAt H (fderiv ℝ H (ofR4 x)) (tnbOf x) :=
      (hH.differentiable (by simp) (ofR4 x)).hasFDerivAt
    have h2 := h1.comp x tnbOf.hasFDerivAt
    exact congrArg (fun L : R4 →L[ℝ] ℝ => L v) h2.fderiv
  have hs : ∀ i : Fin 4, ofR4 (Pi.single i 1) = (Pi.single (i : Fin (2 * (1 + 1))) 1 : V 1) :=
    fun i => rfl
  unfold hamiltonianVectorField HryniewiczCriterion.partialDeriv
  simp only [hf, hs]
  funext k
  fin_cases k <;> simp [toR4, hamVF, j0, grad]

private theorem tnb_hvf_fderiv (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (x v : R4) :
    fderiv ℝ (hamiltonianVectorField (fun z => H (ofR4 z))) x v =
      toR4 (fderiv ℝ (hamVF H) (ofR4 x) (ofR4 v)) := by
  have e : hamiltonianVectorField (fun z => H (ofR4 z)) = tnbTo ∘ hamVF H ∘ tnbOf :=
    funext fun x => tnb_hvf H hH x
  have h1 : HasFDerivAt (hamVF H) (fderiv ℝ (hamVF H) (ofR4 x)) (tnbOf x) :=
    ((tnb_ham_smooth H hH).differentiable (by simp) (ofR4 x)).hasFDerivAt
  have h2 := tnbTo.hasFDerivAt.comp x (h1.comp x tnbOf.hasFDerivAt)
  rw [e, h2.fderiv]; rfl

private theorem tnb_ode_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E)
    (hF : ContDiff ℝ ∞ F) (y : ℝ → E) (hy : ∀ s, HasDerivAt y (F (y s)) s) : ContDiff ℝ ∞ y := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hy s).continuousAt)
  | succ n ih =>
    have : deriv y = fun s => F (y s) := funext fun s => (hy s).deriv
    push_cast
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun s => (hy s).differentiableAt, by simp, ?_⟩
    rw [this]
    exact (hF.of_le (by exact_mod_cast le_top)).comp ih

/-- `ω₀` of two solutions of the linearized equation is constant. -/
private theorem tnb_W_const (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (T : ℝ) (y u v : ℝ → V 1)
    (hu : ∀ s, HasDerivAt u (T • fderiv ℝ (hamVF H) (y s) (u s)) s)
    (hv : ∀ s, HasDerivAt v (T • fderiv ℝ (hamVF H) (y s) (v s)) s) (s : ℝ) :
    tnbW (u s) (v s) = tnbW (u 0) (v 0) := by
  have h : ∀ s, HasDerivAt (fun s => tnbW (u s) (v s)) 0 s := fun s => by
    refine (tnb_W_deriv (hu s) (hv s)).congr_deriv ?_
    have := tnbW_dham H hH (y s) (u s) (v s)
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    linear_combination T * this
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) s 0

/-- Index at least `3` produces a solution of the angular equation gaining more than `2π`. -/
private theorem tnb_gain (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h : 3 ≤ HryniewiczCriterion.czIndexOfPath φ) :
    ∃ (s₀ : ℝ) (θ : ℝ → ℝ), HryniewiczCriterion.IsAngleLift φ s₀ θ ∧ 2 * π < θ 1 - s₀ := by
  have hb : 1 < sSup (HryniewiczCriterion.windingInterval φ) := by
    have h2 : 2 ≤ ⌈sSup (HryniewiczCriterion.windingInterval φ)⌉ := by
      unfold HryniewiczCriterion.czIndexOfPath at h
      simp only at h
      split_ifs at h <;> omega
    have := Int.lt_ceil.1 (show (1 : ℤ) < _ from h2)
    exact_mod_cast this
  have hne : (HryniewiczCriterion.windingInterval φ).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0, Real.sSup_empty] at hb
    norm_num at hb
  obtain ⟨d, ⟨s₀, -, θ, hθ, rfl⟩, hd⟩ := exists_lt_of_lt_csSup hne hb
  refine ⟨s₀, θ, hθ, ?_⟩
  rwa [lt_div_iff₀ Real.two_pi_pos, one_mul] at hd

/-- Two continuous angles on `[0, 1]` that agree at `0` and modulo `2π`. -/
private theorem tnb_angle_le (θ α : ℝ → ℝ) (hθ : ContinuousOn θ (Icc 0 1)) (hα : Continuous α)
    (h0 : θ 0 = α 0) (h : ∀ t ∈ Icc (0 : ℝ) 1, Real.cos (θ t - α t) = 1) : θ 1 ≤ α 1 := by
  by_contra hlt
  push_neg at hlt
  have hc : ContinuousOn (fun t => θ t - α t) (Icc 0 1) := hθ.sub hα.continuousOn
  have hmem : min (θ 1 - α 1) π ∈ Icc (θ 0 - α 0) (θ 1 - α 1) :=
    ⟨by rw [h0, sub_self]; exact le_min (by linarith) Real.pi_pos.le, min_le_left _ _⟩
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc zero_le_one hc hmem
  have h1 := h t ht
  simp only at hte
  have hp : 0 < min (θ 1 - α 1) π := lt_min (by linarith) Real.pi_pos
  have hle : min (θ 1 - α 1) π ≤ π := min_le_right _ _
  rw [hte, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])] at h1
  linarith

/-- A slower angle function of winding one along an orbit of index at least `3`. -/
private theorem tnbb_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)))
    (himg : Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)))
    (hact : P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, α (s + 1) = α s + 2 * π) ∧
      ∀ w : ℝ → V 1, Differentiable ℝ w →
        (∀ s, fderiv ℝ H (ofR4 (R.x (R.T * s))) (w s) = 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) ≠ 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) =
          (‖xiCoordC H (ofR4 (R.x (R.T * s))) (w s)‖ : ℂ) * Complex.exp ((α s : ℂ) * Complex.I)) →
        ∀ s, tnbW (w s) (deriv w s -
          R.T • fderiv ℝ (hamVF H) (ofR4 (R.x (R.T * s))) (w s)) < 0 := by
  set y : ℝ → V 1 := fun s => ofR4 (R.x (R.T * s)) with hydef
  set T := R.T with hT
  have hyS : ∀ s, H (y s) = 1 := fun s => R.trajectory.2 (T * s)
  have hmul : ∀ s : ℝ, HasDerivAt (fun s : ℝ => T * s) T s := fun s => by
    simpa using (hasDerivAt_id s).const_mul T
  have hy : ∀ s, HasDerivAt y (T • hamVF H (y s)) s := fun s => by
    have h1 := (R.trajectory.1 (T * s)).scomp s (hmul s)
    have h2 := tnbOf.hasFDerivAt.comp_hasDerivAt s h1
    rw [map_smul, tnb_hvf H hH.1] at h2
    exact h2
  have hyC : ContDiff ℝ ∞ y := tnb_ode_smooth (fun z => T • hamVF H z)
    ((tnb_ham_smooth H hH.1).const_smul T) y hy
  have hper : ∀ s, y (s + 1) = y s := fun s => by
    simp only [hydef, mul_add, mul_one]; rw [R.periodic]
  obtain ⟨g, hg, hg1, hg2, hkey⟩ := tnbb_speed H hH T y hyS hyC hy hper
  -- the linearized flow
  have hB : Continuous fun t => ContinuousLinearMap.compL ℝ R4 R4 R4
      (fderiv ℝ (hamiltonianVectorField (fun x => H (ofR4 x))) (R.x t)) := by
    refine (ContinuousLinearMap.compL ℝ R4 R4 R4).continuous.comp ?_
    have e : hamiltonianVectorField (fun z => H (ofR4 z)) = tnbTo ∘ hamVF H ∘ tnbOf :=
      funext fun x => tnb_hvf H hH.1 x
    have hs : ContDiff ℝ ∞ (hamiltonianVectorField (fun x => H (ofR4 x))) := by
      rw [e]; exact tnbTo.contDiff.comp ((tnb_ham_smooth H hH.1).comp tnbOf.contDiff)
    exact (hs.continuous_fderiv (by simp)).comp
      (continuous_iff_continuousAt.2 fun t => (R.trajectory.1 t).continuousAt)
  obtain ⟨Y, ⟨hY0, hY⟩, -⟩ := AsymptoticOperator.linearODE_existsUnique _ hB
    (ContinuousLinearMap.id ℝ R4)
  obtain ⟨s₀, θ, ⟨hθc, hθ0, hθ⟩, hgain⟩ := tnb_gain _ (hcz R himg hact Y ⟨hY0, hY⟩)
  have hsol : ∀ v : V 1, ∀ s, HasDerivAt (fun s => ofR4 (Y (T * s) (toR4 v)))
      (T • fderiv ℝ (hamVF H) (y s) (ofR4 (Y (T * s) (toR4 v)))) s := by
    intro v s
    have h1 := ((hY (T * s)).clm_apply (hasDerivAt_const (T * s) (toR4 v))).scomp s (hmul s)
    have h2 := tnbOf.hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    rw [map_smul]
    congr 1
    simp only [map_zero, add_zero]
    change ofR4 (fderiv ℝ (hamiltonianVectorField (fun x => H (ofR4 x))) (R.x (T * s))
      (Y (T * s) (toR4 v))) = _
    rw [tnb_hvf_fderiv H hH.1]; rfl
  obtain ⟨a1, a2, a3, a4, a5, -, -⟩ := tnb_frame H hH (y 0) (hyS 0)
  set E1 := tnbE1 H (y 0)
  set E2 := tnbE2 H (y 0)
  let v₁ : V 1 := Real.cos s₀ • E1 + Real.sin s₀ • E2
  let v₂ : V 1 := -Real.sin s₀ • E1 + Real.cos s₀ • E2
  let w : ℝ → V 1 := fun s => ofR4 (Y (T * s) (toR4 v₁))
  let w₂ : ℝ → V 1 := fun s => ofR4 (Y (T * s) (toR4 v₂))
  have hw0 : w 0 = v₁ := by simp only [w, mul_zero, hY0]; rfl
  have hw20 : w₂ 0 = v₂ := by simp only [w₂, mul_zero, hY0]; rfl
  have hX : ∀ s, HasDerivAt (fun s => hamVF H (y s))
      (T • fderiv ℝ (hamVF H) (y s) (hamVF H (y s))) s := fun s => by
    have := (((tnb_ham_smooth H hH.1).differentiable (by simp) (y s)).hasFDerivAt).comp_hasDerivAt s
      (hy s)
    rw [map_smul] at this
    exact this
  have htan : ∀ v : V 1, fderiv ℝ H (y 0) v = 0 → ∀ s,
      fderiv ℝ H (y s) (ofR4 (Y (T * s) (toR4 v))) = 0 := by
    intro v hv s
    have h1 := tnb_W_const H hH.1 T y _ _ hX (hsol v) s
    simp only [tnbW_ham, mul_zero, hY0] at h1
    have h2 : ofR4 ((ContinuousLinearMap.id ℝ R4) (toR4 v)) = v := rfl
    rw [h2, hv] at h1
    linarith
  have hwT : ∀ s, fderiv ℝ H (y s) (w s) = 0 := htan v₁ (by simp [v₁, a1, a2])
  have hw2T : ∀ s, fderiv ℝ H (y s) (w₂ s) = 0 := htan v₂ (by simp [v₂, a1, a2])
  have b3 : tnbW E2 E1 = -1 := by rw [tnbW_anti, a3]
  have hw12 : ∀ s, tnbW (w s) (w₂ s) = 1 := by
    intro s
    rw [tnb_W_const H hH.1 T y w w₂ (hsol v₁) (hsol v₂) s, hw0, hw20]
    simp only [v₁, v₂, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, tnbW_self, a3, b3]
    linear_combination Real.sin_sq_add_cos_sq s₀
  have hwC : ContDiff ℝ ∞ w := by
    have hfs : ContDiff ℝ ∞ fun p : V 1 × V 1 =>
        (T • hamVF H p.1, T • fderiv ℝ (hamVF H) p.1 p.2) :=
      (((tnb_ham_smooth H hH.1).comp contDiff_fst).const_smul T).prodMk
        (((((tnb_ham_smooth H hH.1).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
          contDiff_snd).const_smul T)
    exact contDiff_snd.comp (tnb_ode_smooth _ hfs (fun s => (y s, w s))
      fun s => (hy s).prodMk (hsol v₁ s))
  -- its coordinates
  let c : ℝ → ℂ := fun s => xiCoordC H (y s) (w s)
  have hc : ∀ s, c s = ⟨tnbW (w s) (tnbE2 H (y s)), tnbW (tnbE1 H (y s)) (w s)⟩ := fun s =>
    tnb_xiCoordC H (y s) (w s)
  have hcC : ContDiff ℝ ∞ c := by
    have h1 : ContDiff ℝ ∞ fun s => tnbE1 H (y s) := contDiff_iff_contDiffAt.2 fun s =>
      (tnb_frame H hH (y s) (hyS s)).2.2.2.2.2.1.comp s hyC.contDiffAt
    have h2 : ContDiff ℝ ∞ fun s => tnbE2 H (y s) := contDiff_iff_contDiffAt.2 fun s =>
      (tnb_frame H hH (y s) (hyS s)).2.2.2.2.2.2.comp s hyC.contDiffAt
    rw [show c = fun s => Complex.equivRealProdCLM.symm
      (tnbW (w s) (tnbE2 H (y s)), tnbW (tnbE1 H (y s)) (w s)) from funext hc]
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((tnb_W_smooth hwC h2).prodMk (tnb_W_smooth h1 hwC))
  have hcne : ∀ s, c s ≠ 0 := by
    intro s h
    rw [hc] at h
    have h1 : tnbW (w s) (tnbE2 H (y s)) = 0 := congrArg Complex.re h
    have h2 : tnbW (tnbE1 H (y s)) (w s) = 0 := congrArg Complex.im h
    have h3 := tnb_decomp H hH (y s) (hyS s) (w s) (hwT s)
    rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add] at h3
    have h4 := hw12 s
    rw [h3, map_smul, ContinuousLinearMap.smul_apply, tnbW_ham, hw2T] at h4
    simp at h4
  have hc0 : c 0 = Complex.exp ((s₀ : ℂ) * Complex.I) := by
    rw [hc, hw0, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    change (⟨tnbW v₁ E2, tnbW E1 v₁⟩ : ℂ) = _
    apply Complex.ext <;>
      simp [v₁, map_add, map_smul, tnbW_self, a3, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hcd : ∀ s, HasDerivAt c (deriv c s) s := fun s =>
    (hcC.differentiable (by simp) s).hasDerivAt
  have hcdc : Continuous (deriv c) := hcC.continuous_deriv (by simp)
  have hqc : Continuous fun s => deriv c s / c s := hcdc.div hcC.continuous hcne
  let α : ℝ → ℝ := fun s => s₀ + (∫ t in (0 : ℝ)..s, deriv c t / c t).im
  have hα : ∀ s, HasDerivAt α (deriv c s / c s).im s := fun s => by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable 0 s)
      (hqc.stronglyMeasurableAtFilter _ _) hqc.continuousAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1).const_add s₀
  have hpol : ∀ s, c s = (‖c s‖ : ℂ) * Complex.exp ((α s : ℂ) * Complex.I) := by
    intro s
    have h1 := eq_mul_exp_integral_div_of_hasDerivAt hcd hcdc hcne s
    set I := ∫ t in (0 : ℝ)..s, deriv c t / c t with hI
    have h2 : c s = Real.exp I.re * Complex.exp ((α s : ℂ) * Complex.I) := by
      rw [h1, hc0, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [α]
      apply Complex.ext <;> simp [hI]
    have h3 : ‖c s‖ = Real.exp I.re := by
      rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h3]; exact h2
  have hode : ∀ s, HasDerivAt α (g (s, α s)) s := by
    intro s
    have h1 := hkey w (hwC.differentiable (by simp)) hwT α _ hα hpol s
    have h2 : deriv w s = T • fderiv ℝ (hamVF H) (y s) (w s) := (hsol v₁ s).deriv
    rw [h2, sub_self, map_zero] at h1
    have h3 : ‖xiCoordC H (y s) (w s)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hcne s))
    have h4 := (mul_eq_zero.1 h1.symm).resolve_left h3
    exact (hα s).congr_deriv (by linarith)
  have hα0 : α 0 = s₀ := by simp [α]
  -- comparison with the angle of the index
  have hle : θ 1 ≤ α 1 := by
    refine tnb_angle_le θ α hθc (continuous_iff_continuousAt.2 fun s => (hα s).continuousAt)
      (hθ0.trans hα0.symm) fun t ht => ?_
    obtain ⟨r, hr, hrθ⟩ := hθ t ht
    have hx := fun i => congrFun hrθ i
    have hcol : (HryniewiczCriterion.linearizedXiPath (fun x => H (ofR4 x)) R Y t).mulVec
        (HryniewiczCriterion.rotationVector s₀) = ![(c t).re, (c t).im] := by
      have hX1 : ∀ v : V 1, ∀ r : ℝ, tnbW (v - r • hamVF H (y t)) (tnbE2 H (y t)) =
          tnbW v (tnbE2 H (y t)) ∧ tnbW (tnbE1 H (y t)) (v - r • hamVF H (y t)) =
            tnbW (tnbE1 H (y t)) v := by
        intro v r
        have hf := tnb_frame H hH (y t) (hyS t)
        constructor
        · rw [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
            tnbW_ham, hf.2.1]; simp
        · rw [map_sub, map_smul, tnbW_anti _ (hamVF H (y t)), tnbW_ham, hf.1]; simp
      have hent : ∀ v : V 1, HryniewiczCriterion.xiCoords (fun x => H (ofR4 x)) (R.x (T * t))
          (HryniewiczCriterion.reebProjection (fun x => H (ofR4 x)) (R.x (T * t))
            (Y (T * t) (toR4 v))) = ![tnbW (ofR4 (Y (T * t) (toR4 v))) (tnbE2 H (y t)),
              tnbW (tnbE1 H (y t)) (ofR4 (Y (T * t) (toR4 v)))] := by
        intro v
        unfold HryniewiczCriterion.reebProjection
        rw [tnb_hvf H hH.1]
        obtain ⟨h1, h2⟩ := hX1 (ofR4 (Y (T * t) (toR4 v)))
          (HryniewiczCriterion.liouvilleForm (R.x (T * t)) (Y (T * t) (toR4 v)) /
            HryniewiczCriterion.liouvilleForm (R.x (T * t)) (toR4 (hamVF H (ofR4 (R.x (T * t))))))
        rw [← h1, ← h2, tnbW_apply, tnbW_apply, tnb_omega, tnb_omega]
        rfl
      have hwt : w t = Real.cos s₀ • ofR4 (Y (T * t) (toR4 E1)) +
          Real.sin s₀ • ofR4 (Y (T * t) (toR4 E2)) := by
        change tnbOf (Y (T * t) (tnbTo v₁)) = _
        simp only [v₁, map_add, map_smul]; rfl
      have hE1 : HryniewiczCriterion.xiFrame1 (fun x => H (ofR4 x)) (R.x 0) = toR4 E1 := by
        simp only [E1, hydef, mul_zero]; rfl
      have hE2 : HryniewiczCriterion.xiFrame2 (fun x => H (ofR4 x)) (R.x 0) = toR4 E2 := by
        simp only [E2, hydef, mul_zero]; rfl
      have hm : ∀ i j, HryniewiczCriterion.linearizedXiPath (fun x => H (ofR4 x)) R Y t i j =
          HryniewiczCriterion.xiCoords (fun x => H (ofR4 x)) (R.x (T * t))
          (HryniewiczCriterion.reebProjection (fun x => H (ofR4 x)) (R.x (T * t))
            (Y (T * t) (toR4 (![E1, E2] j)))) i := by
        intro i j
        unfold HryniewiczCriterion.linearizedXiPath
        rw [hE1, hE2, Matrix.of_apply]
        fin_cases j <;> rfl
      rw [hc, hwt]
      funext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm, hent,
        HryniewiczCriterion.rotationVector]
      fin_cases i
      · simp; ring
      · simp; ring
    rw [hcol] at hrθ
    have e1 : (c t).re = r * Real.cos (θ t) := by
      have := congrFun hrθ 0; simpa [HryniewiczCriterion.rotationVector] using this
    have e2 : (c t).im = r * Real.sin (θ t) := by
      have := congrFun hrθ 1; simpa [HryniewiczCriterion.rotationVector] using this
    have hp := hpol t
    obtain ⟨e3, e4⟩ := tnb_polar_aux hp
    have hn : ‖c t‖ = r := by
      have h1 : ‖c t‖ ^ 2 = r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, e1, e2]
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ t)
      exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 h1
    rw [hn] at e3 e4
    have f1 := mul_left_cancel₀ hr.ne' (e1.symm.trans e3)
    have f2 := mul_left_cancel₀ hr.ne' (e2.symm.trans e4)
    rw [Real.cos_sub, f1, f2]
    linear_combination Real.sin_sq_add_cos_sq (α t)
  obtain ⟨b, β, hb, hβC, hβ, hβp⟩ := tnba_main g hg hg1 hg2 α hode (by rw [hα0]; linarith)
  refine ⟨β, hβC, hβp, fun u hu huT hune hupol s => ?_⟩
  rw [hkey u hu huT β _ hβ hupol s]
  have : 0 < ‖xiCoordC H (y s) (u s)‖ := norm_pos_iff.2 (hune s)
  have h2 : 0 < ‖xiCoordC H (y s) (u s)‖ ^ 2 := by positivity
  nlinarith [mul_pos h2 hb]


end TNBB3

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)))
    (himg : Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)))
    (hact : P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, α (s + 1) = α s + 2 * π) ∧
      ∀ w : ℝ → V 1, Differentiable ℝ w →
        (∀ s, fderiv ℝ H (ofR4 (R.x (R.T * s))) (w s) = 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) ≠ 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) =
          (‖xiCoordC H (ofR4 (R.x (R.T * s))) (w s)‖ : ℂ) * Complex.exp ((α s : ℂ) * Complex.I)) →
        ∀ s, omega0 (w s) (deriv w s -
          R.T • fderiv ℝ (hamVF H) (ofR4 (R.x (R.T * s))) (w s)) < 0 :=
  by simpa only [tnbW_apply] using tnbb_main H hH P hcz R himg hact

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Along a periodic orbit of index at least `3` there is a smooth angle `α` that gains `2π` per period, such
that every field `w` tangent to `S` whose `ξ`-coordinate has argument `α` satisfies
`ω₀(w, w' - T DX_H w) < 0`. -/
theorem exists_angle_omega0_linearized_neg (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)))
    (himg : Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)))
    (hact : P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, α (s + 1) = α s + 2 * π) ∧
      ∀ w : ℝ → V 1, Differentiable ℝ w →
        (∀ s, fderiv ℝ H (ofR4 (R.x (R.T * s))) (w s) = 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) ≠ 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) =
          (‖xiCoordC H (ofR4 (R.x (R.T * s))) (w s)‖ : ℂ) * Complex.exp ((α s : ℂ) * Complex.I)) →
        ∀ s, omega0 (w s) (deriv w s -
          R.T • fderiv ℝ (hamVF H) (ofR4 (R.x (R.T * s))) (w s)) < 0 := by
  first
  | exact _root_.solution H hH P hcz R himg hact
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
