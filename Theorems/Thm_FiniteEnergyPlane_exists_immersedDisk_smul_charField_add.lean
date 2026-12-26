import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_exists_embedding_pullback_eq_add_fderiv
import Theorems.Thm_FiniteEnergyPlane_exists_thickening_of_isImmersedDisk
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_omega0_antisymm
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The exterior derivative of a one-form. -/
private noncomputable def cldD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : E → E →L[ℝ] ℝ) (p u w : E) : ℝ :=
  fderiv ℝ α p u w - fderiv ℝ α p w u

private noncomputable def cldA : ℂ × ℝ := ((1 : ℂ), 0)
private noncomputable def cldB : ℂ × ℝ := (Complex.I, 0)
private noncomputable def cldC : ℂ × ℝ := (0, 1)

private theorem cld_dec (w : ℂ × ℝ) : w = w.1.re • cldA + w.1.im • cldB + w.2 • cldC := by
  ext <;> simp [cldA, cldB, cldC]

private noncomputable def cldY (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  cldD α p cldB cldC • cldA + cldD α p cldC cldA • cldB + cldD α p cldA cldB • cldC

private theorem cldY_ker (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (p w : ℂ × ℝ) : cldD α p (cldY α p) w = 0 := by
  rw [cld_dec w]
  simp only [cldY, cldD, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem cldY_snd (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (p : ℂ × ℝ) : (cldY α p).2 = cldD α p cldA cldB := by
  simp [cldY, cldA, cldB, cldC]

private theorem cld_omega (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + (u 2 * v 3 - u 3 * v 2) := by
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

/-- `λ₀` as a continuous bilinear map. -/
private noncomputable def cldL : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap : (V 1 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V 1 →L[ℝ] ℝ)).toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun x v : V 1 => liouville x v)
      (fun a b c => by simp only [liouville, cld_omega, Pi.add_apply]; ring)
      (fun a b c => by simp only [liouville, cld_omega, Pi.smul_apply, smul_eq_mul]; ring)
      (fun a b c => by simp only [liouville, cld_omega, Pi.add_apply]; ring)
      (fun a b c => by simp only [liouville, cld_omega, Pi.smul_apply, smul_eq_mul]; ring))

private theorem cldL_apply (x v : V 1) : cldL x v = liouville x v := rfl

/-- The scaled pullback of `λ₀`. -/
private noncomputable def cldα (W : ℂ → ℝ) (P : ℂ × ℝ → V 1) (p : ℂ × ℝ) : (ℂ × ℝ) →L[ℝ] ℝ :=
  W p.1 • (cldL (P p)).comp (fderiv ℝ P p)

private theorem cldα_apply (W : ℂ → ℝ) (P : ℂ × ℝ → V 1) (p w : ℂ × ℝ) :
    cldα W P p w = W p.1 * liouville (P p) (fderiv ℝ P p w) := rfl

private theorem cldα_smooth {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) {P : ℂ × ℝ → V 1} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P U) : ContDiffOn ℝ ∞ (cldα W P) U :=
  ((hW.comp contDiff_fst).contDiffOn).smul
    ((cldL.contDiff.comp_contDiffOn hP).clm_comp (hP.fderiv_of_isOpen hU (by simp)))

private theorem cldα_D {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) {P : ℂ × ℝ → V 1} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P U) (p : ℂ × ℝ) (hp : p ∈ U) (u w : ℂ × ℝ) :
    cldD (cldα W P) p u w = W p.1 * omega0 (fderiv ℝ P p u) (fderiv ℝ P p w) +
      fderiv ℝ W p.1 u.1 * liouville (P p) (fderiv ℝ P p w) -
      fderiv ℝ W p.1 w.1 * liouville (P p) (fderiv ℝ P p u) := by
  have hPp : ContDiffAt ℝ ∞ P p := hP.contDiffAt (hU.mem_nhds hp)
  have d1 : HasFDerivAt (fun q : ℂ × ℝ => W q.1) ((fderiv ℝ W p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (hW.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have d2 : HasFDerivAt P (fderiv ℝ P p) p := (hPp.differentiableAt (by simp)).hasFDerivAt
  have d3 : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) p) p :=
    ((hPp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have d0 : HasFDerivAt (cldα W P) (fderiv ℝ (cldα W P) p) p :=
    (((cldα_smooth hW hU hP).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ u w, fderiv ℝ (cldα W P) p u w = W p.1 * (liouville (fderiv ℝ P p u) (fderiv ℝ P p w) +
      liouville (P p) (fderiv ℝ (fderiv ℝ P) p u w)) + fderiv ℝ W p.1 u.1 * liouville (P p) (fderiv ℝ P p w) := by
    intro u w
    have e1 := d0.clm_apply (hasFDerivAt_const w p)
    have e2 := (cldL.hasFDerivAt.comp p d2).clm_apply (d3.clm_apply (hasFDerivAt_const w p))
    have e3 := d1.mul e2
    have e4 : (fun q => cldα W P q w) = fun q => W q.1 * (cldL (P q)) (fderiv ℝ P q w) := rfl
    have e5 := e1.unique (by rw [e4]; exact e3)
    have e6 := congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℝ => L u) e5
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', cldL_apply, Function.comp_apply] at e6
    rw [e6]; ring
  have hsym : fderiv ℝ (fderiv ℝ P) p u w = fderiv ℝ (fderiv ℝ P) p w u :=
    (hPp.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq u w
  rw [cldD, key, key, hsym]
  simp only [liouville, cld_omega]
  ring

private theorem exists_immersedDisk_smul_charField_add_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (W : ℂ → ℝ) (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) (K : Set ℂ) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r)
    (hdiv : ∀ z ∈ K, (fderiv ℝ (fun w => W w • charField e w) z 1).re +
      (fderiv ℝ (fun w => W w • charField e w) z Complex.I).im ≠ 0)
    (O : Set (V 1)) (hO : IsOpen O) (heO : MapsTo e K O) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ (e' : ℂ → V 1) (g : ℂ → ℝ), IsImmersedDisk H e' r ∧
        (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r)) ∧ MapsTo e' K O ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
        ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧
          charField e' z = g z • (W z • charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) := by
  classical
  obtain ⟨P, U₀, hU₀, hzU₀, hP₀, hPH₀, hPe, hPi₀, hPinj₀⟩ := exists_thickening_of_isImmersedDisk H hH e ρ r he hrρ
  obtain ⟨hes, hρ, hmap, hdinj⟩ := id he
  set U : Set (ℂ × ℝ) := U₀ ∩ P ⁻¹' O with hUdef
  have hU : IsOpen U := hP₀.continuousOn.isOpen_inter_preimage hU₀ hO
  have hP : ContDiffOn ℝ ∞ P U := hP₀.mono inter_subset_left
  have hKρ : ∀ z ∈ K, z ∈ ball (0 : ℂ) ρ := fun z hz => ball_subset_ball hrρ.le (hKr hz)
  have hzU : ∀ z ∈ K, (z, (0 : ℝ)) ∈ U := fun z hz =>
    ⟨hzU₀ z (ball_subset_closedBall (hKr hz)), by change P (z, 0) ∈ O; rw [hPe z (hKρ z hz)]; exact heO hz⟩
  have hed : Differentiable ℝ e := hes.differentiable (by simp)
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hinc : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => (z, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z := fun z =>
    (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
  have hPd0 : ∀ z ∈ ball (0 : ℂ) ρ, (z, (0 : ℝ)) ∈ U₀ → ∀ v, fderiv ℝ P (z, 0) (v, 0) = fderiv ℝ e z v := by
    intro z hz hzU v
    have h1 := (((hP₀.contDiffAt (hU₀.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt).comp z (hinc z)
    have h2 : P ∘ (fun z : ℂ => (z, (0 : ℝ))) =ᶠ[𝓝 z] e := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hPe w hw
    have h3 := h1.unique ((hed z).hasFDerivAt.congr_of_eventuallyEq h2)
    simpa using congrArg (fun L : ℂ →L[ℝ] V 1 => L v) h3
  set α := cldα W P with hα
  have hαs : ContDiffOn ℝ ∞ α U := cldα_smooth hW hU hP
  have hα0 : ∀ z ∈ ball (0 : ℂ) ρ, (z, (0 : ℝ)) ∈ U₀ → ∀ v, α (z, 0) (v, 0) = W z * liouville (e z) (fderiv ℝ e z v) := by
    intro z hz hzU v
    rw [hα, cldα_apply, hPd0 z hz hzU, hPe z hz]
  -- density
  have hdens : ∀ z ∈ K, cldD α (z, 0) cldA cldB ≠ 0 := by
    intro z hz
    convert hdiv z hz using 1
    have hzρ := hKρ z hz
    have hWV : Differentiable ℝ (fun w => W w • charField e w) :=
      (hW.smul (contDiff_charField e hes)).differentiable (by simp)
    have hα' : ∀ v : ℂ × ℝ, HasFDerivAt (fun w : ℂ => α (w, 0) v)
        (((fderiv ℝ α (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)).flip v) z := by
      intro v
      have h1 := (((hαs.contDiffAt (hU.mem_nhds (hzU z hz))).differentiableAt (by simp)).hasFDerivAt).comp z (hinc z)
      have h2 := h1.clm_apply (hasFDerivAt_const v z)
      refine h2.congr_fderiv ?_
      ext <;> simp
    have hev : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) ρ ∧ (w, (0 : ℝ)) ∈ U₀ := by
      refine (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzρ) fun _ h => h).and ?_
      exact (continuous_id.prodMk continuous_const).continuousAt.eventually (hU₀.mem_nhds (hzU z hz).1)
    have hre : HasFDerivAt (fun w => (W w • charField e w).re) (Complex.reCLM.comp (fderiv ℝ (fun w => W w • charField e w) z)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hWV z).hasFDerivAt
    have him : HasFDerivAt (fun w => (W w • charField e w).im) (Complex.imCLM.comp (fderiv ℝ (fun w => W w • charField e w) z)) z :=
      Complex.imCLM.hasFDerivAt.comp z (hWV z).hasFDerivAt
    have e1 := (hα' cldB).unique (hre.congr_of_eventuallyEq (by
      filter_upwards [hev] with w hw
      rw [cldB, hα0 w hw.1 hw.2]; simp [charField, dt]))
    have e2 := (hα' cldA).unique (him.neg.congr_of_eventuallyEq (by
      filter_upwards [hev] with w hw
      rw [cldA, hα0 w hw.1 hw.2]; simp [charField, ds]))
    have e1' := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) e1
    have e2' := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) e2
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.neg_apply, Complex.reCLM_apply, Complex.imCLM_apply] at e1' e2'
    rw [cldD, show (cldA : ℂ × ℝ) = ((1 : ℂ), 0) from rfl, show (cldB : ℂ × ℝ) = (Complex.I, 0) from rfl] at *
    linarith
  -- contact condition
  have hcont : ∀ z ∈ K, α (z, 0) (cldY α (z, 0)) ≠ 0 := by
    intro z hz h0
    have hp := hzU z hz
    have hHx : H (P (z, 0)) = 1 := hPH₀ _ hp.1
    have hPd := ((hP.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    set Y := cldY α (z, 0) with hYd
    set L := fderiv ℝ P (z, 0) with hL
    set x := P (z, 0) with hx
    have hY0 : Y ≠ 0 := fun h => hdens z hz (by rw [← cldY_snd, ← hYd, h]; rfl)
    have hLi : Function.Injective L := hPi₀ _ hp.1
    have hHL : ∀ w, fderiv ℝ H x (L w) = 0 := by
      intro w
      have hev : (H ∘ P) =ᶠ[𝓝 (z, 0)] fun _ => (1 : ℝ) := by
        filter_upwards [hU.mem_nhds hp] with y hy using hPH₀ y hy.1
      have h1 := hev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (hHd _) hPd] at h1
      simpa using congrArg (fun M : (ℂ × ℝ) →L[ℝ] ℝ => M w) h1
    have hdHx := hH.2.2 x hHx
    have hsurj : ∀ v, fderiv ℝ H x v = 0 → ∃ w, L w = v := by
      have h1 : LinearMap.range (L : (ℂ × ℝ) →ₗ[ℝ] V 1) ≤ LinearMap.ker (fderiv ℝ H x : V 1 →ₗ[ℝ] ℝ) := by
        rintro _ ⟨w, rfl⟩; exact hHL w
      have h2 : Module.finrank ℝ (LinearMap.range (L : (ℂ × ℝ) →ₗ[ℝ] V 1)) = 3 := by
        rw [LinearMap.finrank_range_of_inj hLi]
        simp [Module.finrank_prod, Complex.finrank_real_complex]
      have h3 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H x : V 1 →ₗ[ℝ] ℝ)
      have h4 : Module.finrank ℝ (V 1) = 4 := by simp [V]
      have h5 : 0 < Module.finrank ℝ (LinearMap.range (fderiv ℝ H x : V 1 →ₗ[ℝ] ℝ)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        exact ⟨⟨_, ⟨x, rfl⟩⟩, fun h => hdHx.ne' (congrArg Subtype.val h)⟩
      have h6 := Submodule.eq_of_le_of_finrank_le h1 (by omega)
      intro v hv
      have : v ∈ LinearMap.ker (fderiv ℝ H x : V 1 →ₗ[ℝ] ℝ) := hv
      rw [← h6] at this
      exact this
    have hW1 := hW0 z
    have hlY : liouville x (L Y) = 0 := by
      have : W z * liouville x (L Y) = 0 := h0
      exact (mul_eq_zero.1 this).resolve_left hW1.ne'
    have hdY : ∀ w, W z * omega0 (L Y) (L w) + fderiv ℝ W z Y.1 * liouville x (L w) = 0 := by
      intro w
      have h1 := cldY_ker α (z, 0) w
      rw [← hYd, hα, cldα_D hW hU hP _ hp] at h1
      change W z * omega0 (L Y) (L w) + fderiv ℝ W z Y.1 * liouville x (L w) - fderiv ℝ W z w.1 * liouville x (L Y) = 0 at h1
      rw [hlY] at h1; linarith
    obtain ⟨-, hR1, hR2, hR3⟩ := reeb_spec H hH x hHx
    obtain ⟨ρ', hρ'⟩ := hsurj _ hR2
    have hdW : fderiv ℝ W z Y.1 = 0 := by
      have h1 := hdY ρ'
      rw [hρ', omega0_antisymm, hR3 _ (hHL Y), hR1] at h1; linarith
    have hom : ∀ v, omega0 (L Y) v = 0 := by
      intro v
      set c := fderiv ℝ H x v / fderiv ℝ H x x with hc
      obtain ⟨w, hw⟩ := hsurj (v - c • x) (by
        rw [map_sub, map_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hdHx.ne', sub_self])
      have h1 := hdY w
      rw [hw, hdW, zero_mul, add_zero] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left hW1.ne'
      have h3 : omega0 x (L Y) = 0 := by rw [liouville] at hlY; linarith
      simp only [cld_omega, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 h3 ⊢
      linear_combination h2 - c * h3
    have hLY : L Y = 0 := by
      funext i
      change Fin 4 at i
      have k0 := hom (Pi.single (0 : Fin 4) 1)
      have k1 := hom (Pi.single (1 : Fin 4) 1)
      have k2 := hom (Pi.single (2 : Fin 4) 1)
      have k3 := hom (Pi.single (3 : Fin 4) 1)
      rw [cld_omega] at k0 k1 k2 k3
      fin_cases i
      · simpa using k1
      · simpa using k0
      · simpa using k3
      · simpa using k2
    exact hY0 ((injective_iff_map_eq_zero _).1 hLi _ hLY)
  obtain ⟨ε, hε, hpush⟩ := exists_embedding_pullback_eq_add_fderiv α U hU hαs K hK hzU hdens (fun z hz => by
    have h := hcont z hz
    rw [cldY, map_add, map_add, map_smul, map_smul, map_smul] at h
    exact h)
  refine ⟨ε, hε, fun h hh hsupp hhε => ?_⟩
  obtain ⟨Θ, hΘ, hΘi, hΘd, hoff, hΘU, hΘα⟩ := hpush h hh hsupp hhε
  set e' : ℂ → V 1 := fun z => if z ∈ K then P (Θ z) else e z with he'
  have hloc : ∀ z ∉ K, e' =ᶠ[𝓝 z] e := fun z hz => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact if_neg hw
  have hΘU₀ : ∀ z ∈ ball (0 : ℂ) r, Θ z ∈ U₀ := fun z hz => by
    by_cases hzK : z ∈ K
    · exact (hΘU z hzK).1
    · rw [(hoff z hzK).eq_of_nhds]; exact hzU₀ z (ball_subset_closedBall hz)
  have hin : ∀ z ∈ ball (0 : ℂ) r, e' z = P (Θ z) := fun z hz => by
    by_cases hzK : z ∈ K
    · exact if_pos hzK
    · rw [(hoff z hzK).eq_of_nhds, hPe z (ball_subset_ball hrρ.le hz)]; exact if_neg hzK
  have hin' : ∀ z ∈ ball (0 : ℂ) r, e' =ᶠ[𝓝 z] P ∘ Θ := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hin w hw
  have hPΘ : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ P (Θ z) := fun z hz => hP₀.contDiffAt (hU₀.mem_nhds (hΘU₀ z hz))
  have hed' : ∀ z ∈ ball (0 : ℂ) r, ∀ v, fderiv ℝ e' z v = fderiv ℝ P (Θ z) (fderiv ℝ Θ z v) := fun z hz v => by
    rw [(hin' z hz).fderiv_eq, fderiv_comp z ((hPΘ z hz).differentiableAt (by simp)) (hΘ.differentiable (by simp) z)]
    rfl
  refine ⟨e', fun z => (W (Θ z).1)⁻¹ * (if z ∈ K then 1 else (W (Θ z).1) * (W z)⁻¹), ⟨?_, hr, fun z hz => ?_, fun z hz => ?_⟩,
    fun hi z hz w hw hzw => ?_, fun z hz => ?_, hloc, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · exact ((hPΘ z hz).comp z hΘ.contDiffAt).congr_of_eventuallyEq (hin' z hz)
    · exact hes.contDiffAt.congr_of_eventuallyEq (hloc z fun h => hz (hKr h))
  · change H (e' z) = 1; rw [hin z hz]; exact hPH₀ _ (hΘU₀ z hz)
  · intro v w hvw
    rw [hed' z hz, hed' z hz] at hvw
    exact hΘd z (hPi₀ _ (hΘU₀ z hz) hvw)
  · rw [hin z hz, hin w hw] at hzw
    exact hΘi (hPinj₀ hi (hΘU₀ z hz) (hΘU₀ w hw) hzw)
  · rw [hin z (hKr hz)]; exact (hΘU z hz).2
  · have hWz := hW0 z
    by_cases hzK : z ∈ K
    · have hWΘ := hW0 (Θ z).1
      simp only [hzK, if_true, mul_one]
      refine ⟨by positivity, ?_⟩
      have key : ∀ v, liouville (e' z) (fderiv ℝ e' z v) =
          (W (Θ z).1)⁻¹ * (W z * liouville (e z) (fderiv ℝ e z v) + fderiv ℝ h z v) := by
        intro v
        have h1 := hΘα z hzK v
        rw [hα0 z (hKρ z hzK) (hzU z hzK).1, hα, cldα_apply] at h1
        rw [hin z hz, hed' z hz, ← h1, inv_mul_cancel_left₀ hWΘ.ne']
      apply Complex.ext
      · simp only [charField, dt, key, Complex.smul_re, Complex.add_re, smul_eq_mul]
      · simp only [charField, ds, key, Complex.smul_im, Complex.add_im, smul_eq_mul]; ring
    · have hWΘ := hW0 (Θ z).1
      simp only [hzK, if_false]
      rw [inv_mul_cancel_left₀ hWΘ.ne']
      refine ⟨by positivity, ?_⟩
      have h1 := (hloc z hzK).fderiv_eq (𝕜 := ℝ)
      have h2 : fderiv ℝ h z = 0 := by
        have : h =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds fun h' => hzK (hsupp h')] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [this.fderiv_eq]; simp
      have h3 := (hloc z hzK).eq_of_nhds
      have h4 : (⟨dt h z, -ds h z⟩ : ℂ) = 0 := by apply Complex.ext <;> simp [dt, ds, h2]
      rw [h4, add_zero, smul_smul, inv_mul_cancel₀ hWz.ne', one_smul]
      apply Complex.ext <;> simp [charField, dt, ds, h1, h3]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (W : ℂ → ℝ) (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) (K : Set ℂ) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r)
    (hdiv : ∀ z ∈ K, (fderiv ℝ (fun w => W w • charField e w) z 1).re +
      (fderiv ℝ (fun w => W w • charField e w) z Complex.I).im ≠ 0)
    (O : Set (V 1)) (hO : IsOpen O) (heO : MapsTo e K O) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ (e' : ℂ → V 1) (g : ℂ → ℝ), IsImmersedDisk H e' r ∧
        (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r)) ∧ MapsTo e' K O ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
        ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧
          charField e' z = g z • (W z • charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) :=
  exists_immersedDisk_smul_charField_add_aux H hH e ρ r he hr hrρ W hW hW0 K hK hKr hdiv O hO heO

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Realizing a rescaled and exactly perturbed characteristic field by an immersed disk. Let `e` be an immersed disk of radius `ρ` in a strictly star-shaped
level, `1 < r < ρ`, `W > 0` a smooth function, `K` a compact subset of the open ball of radius `r` on which the divergence of `W • charField e` has no
zeros, and `O` an open set containing `e(K)`. There is `ε > 0` such that for every smooth `h` with support in `K` and `|h| < ε` there are an immersed
disk `e'` of radius `r`, equal to `e` near every point off `K`, with `e'(K) ⊆ O`, and injective if `e` is, and a function `g`, positive on the ball of
radius `r`, with `charField e' = g • (W • charField e + (∂ₜh, -∂ₛh))` on that ball. -/
theorem exists_immersedDisk_smul_charField_add (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (W : ℂ → ℝ) (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) (K : Set ℂ) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r)
    (hdiv : ∀ z ∈ K, (fderiv ℝ (fun w => W w • charField e w) z 1).re +
      (fderiv ℝ (fun w => W w • charField e w) z Complex.I).im ≠ 0)
    (O : Set (V 1)) (hO : IsOpen O) (heO : MapsTo e K O) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ (e' : ℂ → V 1) (g : ℂ → ℝ), IsImmersedDisk H e' r ∧
        (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r)) ∧ MapsTo e' K O ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
        ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧
          charField e' z = g z • (W z • charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) := by
  first
  | exact _root_.solution H hH e ρ r he hr hrρ W hW hW0 K hK hKr hdiv O hO heO
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
