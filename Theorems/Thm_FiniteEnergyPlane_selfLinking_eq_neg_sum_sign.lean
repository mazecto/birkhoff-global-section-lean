import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_polar_of_periodic
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_xiCoordC_charField_eq_sum
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_liouville_ofR4_ofR4
import Theorems.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_comp_of_map_add_one
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_HryniewiczCriterion_disk_conormal_pushOff_linking_zero
import Theorems.Thm_HryniewiczCriterion_selfLinking_eq_sub_of_pushOff_winding
import Theorems.Thm_HryniewiczCriterion_exists_circle_param_of_image_eq

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

open HryniewiczCriterion (R4 Plane liouvilleForm hamiltonianVectorField IsLinkingNumber
  HasSelfLinkingNumber orbitLoop pushOffLoop radialNormalize xiFrame1 xiFrame2)

private lemma slfm_xiCoordC_lin (H : V 1 → ℝ) (x u w : V 1) (a b : ℝ) :
    xiCoordC H x (a • u + b • w) = (a : ℂ) * xiCoordC H x u + (b : ℂ) * xiCoordC H x w := by
  apply Complex.ext <;>
  simp [xiCoordC, HryniewiczCriterion.xiCoords, HryniewiczCriterion.omega0, toR4] <;> ring

private lemma slfm_liouville_lin {n : ℕ} (x u w : V n) (a b : ℝ) :
    liouville x (a • u + b • w) = a * liouville x u + b * liouville x w := by
  simp only [liouville, omega0, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : ∑ k, j0 x k * (a * u k + b * w k) = a * ∑ k, j0 x k * u k + b * ∑ k, j0 x k * w k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

private lemma slfm_unique {H : R4 → ℝ} {P : HryniewiczCriterion.PeriodicOrbit H} {n m : ℤ}
    (hn : HasSelfLinkingNumber H P n) (hm : HasSelfLinkingNumber H P m) : n = m := by
  obtain ⟨ε₁, h₁, H₁⟩ := hn
  obtain ⟨ε₂, h₂, H₂⟩ := hm
  have hpos : 0 < min ε₁ ε₂ := lt_min h₁ h₂
  obtain ⟨⟨N, hN, hNN⟩, h3⟩ := H₁ (min ε₁ ε₂ / 2) (by linarith)
    (by linarith [min_le_left ε₁ ε₂])
  have h4 := (H₂ (min ε₁ ε₂ / 2) (by linarith) (by linarith [min_le_right ε₁ ε₂])).2 N hN hNN
  have h5 := h3 N hN hNN
  exact_mod_cast h5.symm.trans h4

private lemma slfm_degree (φ : ℝ → ℝ) (hφ : Continuous φ) (hm : StrictMono φ) (k : ℤ)
    (hper : ∀ s, φ (s + 1) = φ s + 2 * π * k)
    (hne : ∀ s, 0 < s → s < 1 → Complex.exp ((φ s : ℂ) * Complex.I) ≠
      Complex.exp ((φ 0 : ℂ) * Complex.I)) : k = 1 := by
  have h1 : φ 1 = φ 0 + 2 * π * k := by simpa using hper 0
  have h01 : φ 0 < φ 1 := hm one_pos
  have hk : 0 < k := by
    by_contra h
    push Not at h
    have : (k : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  by_contra hk1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Ioo zero_le_one hφ.continuousOn
    (show φ 0 + 2 * π ∈ Set.Ioo (φ 0) (φ 1) by
      constructor <;> nlinarith [Real.pi_pos])
  refine hne s hs.1 hs.2 ?_
  rw [hs']
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma slfm_liouville_hvf (H : R4 → ℝ) (x : R4) :
    liouvilleForm x (hamiltonianVectorField H x) = fderiv ℝ H x x / 2 := by
  have hv : x = ∑ i, x i • (Pi.single i 1 : R4) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have : fderiv ℝ H x x = ∑ i, x i * fderiv ℝ H x (Pi.single i 1) := by
    conv_lhs => rw [hv]
    rw [← hv]
    conv_lhs => rw [hv, map_sum]
    rw [← hv]
    simp
  rw [this, Fin.sum_univ_four]
  simp [liouvilleForm, hamiltonianVectorField, HryniewiczCriterion.partialDeriv]
  try ring

private lemma slfm_omega (u v : V 1) : omega0 u v =
    HryniewiczCriterion.omega0 (toR4 u) (toR4 v) := by
  unfold omega0 dot HryniewiczCriterion.omega0 toR4
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private lemma slfm_omega_smooth {f g : ℝ → R4} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun s => HryniewiczCriterion.omega0 (f s) (g s)) := by
  have h1 := contDiff_pi.1 hf
  have h2 := contDiff_pi.1 hg
  unfold HryniewiczCriterion.omega0
  exact ((((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))).add ((h1 2).mul (h2 3))).sub
    ((h1 3).mul (h2 2))

/-- `V 1 → R4` as a continuous linear map. -/
private noncomputable def slfmL : V 1 →L[ℝ] R4 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

/-- `R4 → V 1` as a continuous linear map. -/
private noncomputable def slfmL' : R4 →L[ℝ] V 1 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

/-- `Plane → ℂ` as a continuous linear map. -/
private noncomputable def slfmI : Plane →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight Complex.I

private lemma slfmI_apply (p : Plane) : slfmI p = ⟨p 0, p 1⟩ := by
  apply Complex.ext <;> simp [slfmI]

private lemma slfmI_inj : Function.Injective slfmI := by
  intro p q h
  rw [slfmI_apply, slfmI_apply] at h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma slfmI_normSq (p : Plane) : ‖slfmI p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm, slfmI_apply, Complex.normSq_mk]; ring

private theorem slfm_main (H₀ : R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (n : ℤ) (hsl : HasSelfLinkingNumber H₀ P n) (H : V 1 → ℝ)
    (hHdef : H = fun y => H₀ (fun k => y (Fin.cast (by norm_num) k)))
    (e : ℂ → V 1) (ρ : ℝ) (hsd : IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ)
    (Z : Finset ℂ) (hZ' : (Z : Set ℂ) ⊆ closedBall 0 1)
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z) (hdet : ∀ z ∈ Z, charDet e z ≠ 0) :
    n = -∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
      ((SignType.sign (charDet e z) : SignType) : ℤ) := by
  have hH : IsStrictlyStarShapedLevel H := by rw [hHdef]; exact (periodicOrbit_bridge H₀).1.2 hH₀
  have hHH : (fun z => H (ofR4 z)) = H₀ := by rw [hHdef]; rfl
  obtain ⟨he, himg, hpos⟩ := hsd
  obtain ⟨heC, hρ1, hmaps, hinj, himm⟩ := id he
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ1
  -- the disk as a map `Plane → R4`
  set E : Plane → R4 := fun p => toR4 (e (slfmI p)) with hE
  have hEC : ContDiff ℝ ∞ E := slfmL.contDiff.comp (heC.comp slfmI.contDiff)
  have hEd : ∀ p v, fderiv ℝ E p v = toR4 (fderiv ℝ e (slfmI p) (slfmI v)) := by
    intro p v
    have h : HasFDerivAt E (slfmL.comp ((fderiv ℝ e (slfmI p)).comp slfmI)) p :=
      slfmL.hasFDerivAt.comp p
        ((heC.differentiable (by simp) (slfmI p)).hasFDerivAt.comp p slfmI.hasFDerivAt)
    rw [h.fderiv]; rfl
  have hto : Function.Injective toR4 := fun a b h => congrArg ofR4 h
  have hmem : ∀ p ∈ HryniewiczCriterion.closedUnitDisk, slfmI p ∈ closedBall (0 : ℂ) 1 := by
    intro p hp
    have h1 : ‖slfmI p‖ ^ 2 ≤ 1 := by rw [slfmI_normSq]; exact hp
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (slfmI p)]
  have hcirc : ∀ p, p ∈ HryniewiczCriterion.unitCircle ↔ ‖slfmI p‖ = 1 := by
    intro p
    have h1 : p ∈ HryniewiczCriterion.unitCircle ↔ ‖slfmI p‖ ^ 2 = 1 := by
      rw [slfmI_normSq]; rfl
    rw [h1]
    constructor
    · intro h; nlinarith [norm_nonneg (slfmI p)]
    · intro h; rw [h]; norm_num
  have hEemb : HryniewiczCriterion.IsSmoothDiskEmbedding E := by
    refine ⟨hEC, ?_, ?_⟩
    · intro p hp q hq h
      exact slfmI_inj (hinj (hsub (hmem p hp)) (hsub (hmem q hq)) (hto h))
    · intro p hp v w h
      rw [hEd, hEd] at h
      exact slfmI_inj (himm _ (hsub (hmem p hp)) (hto h))
  have hES : E '' HryniewiczCriterion.closedUnitDisk ⊆ HryniewiczCriterion.energySurface H₀ := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 : H (e (slfmI p)) = 1 := hmaps (hsub (hmem p hp))
    rw [hHdef] at h1
    exact h1
  have hEbd : E '' HryniewiczCriterion.unitCircle = P.image := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : e (slfmI p) ∈ e '' sphere 0 1 :=
        ⟨_, mem_sphere_zero_iff_norm.2 ((hcirc p).1 hp), rfl⟩
      rw [himg] at h1
      obtain ⟨τ, hτ⟩ := h1
      exact ⟨τ, congrArg toR4 hτ⟩
    · rintro ⟨τ, rfl⟩
      have h1 : ofR4 (P.x τ) ∈ e '' sphere 0 1 := by rw [himg]; exact ⟨τ, rfl⟩
      obtain ⟨z, hz, hz'⟩ := h1
      have hz2 : slfmI ![z.re, z.im] = z := by rw [slfmI_apply]; rfl
      refine ⟨![z.re, z.im], (hcirc _).2 (by rw [hz2]; exact mem_sphere_zero_iff_norm.1 hz), ?_⟩
      show toR4 (e (slfmI ![z.re, z.im])) = P.x τ
      rw [hz2, hz']; rfl
  obtain ⟨u, huC, huper, hucirc, heu⟩ :=
    HryniewiczCriterion.exists_circle_param_of_image_eq H₀ hH₀ P E hEemb hEbd
  obtain hlink := HryniewiczCriterion.disk_conormal_pushOff_linking_zero H₀ hH₀ P hP E hEemb hES
    hEbd u huC huper hucirc heu
  -- the boundary parametrization in `ℂ`
  set c : ℝ → ℂ := fun s => slfmI (u s) with hc
  have hcC : ContDiff ℝ ∞ c := slfmI.contDiff.comp huC
  have hcper : ∀ s, c (s + 1) = c s := fun s => by simp only [hc, huper]
  have hcn : ∀ s, ‖c s‖ = 1 := fun s => (hcirc _).1 (hucirc s)
  have hcs : ∀ s, c s ∈ sphere (0 : ℂ) 1 := fun s => mem_sphere_zero_iff_norm.2 (hcn s)
  have hcb : ∀ s, c s ∈ ball (0 : ℂ) ρ := fun s => hsub (sphere_subset_closedBall (hcs s))
  have hec : ∀ s, e (c s) = ofR4 (P.x (P.T * s)) := fun s => congrArg ofR4 (heu s)
  obtain ⟨φ, kφ, hφC, hφper, hφpol, -⟩ := exists_contDiff_polar_of_periodic c hcC hcper
    (fun s h => by have := hcn s; rw [h] at this; simp at this)
  have hcφ : ∀ s, c s = Complex.exp ((φ s : ℂ) * Complex.I) := by
    intro s
    have := hφpol s
    rw [hcn] at this; simpa using this
  have hφd : ∀ s, HasDerivAt φ (deriv φ s) s := fun s =>
    (hφC.differentiable (by simp) s).hasDerivAt
  have hcd : ∀ s, HasDerivAt c (deriv φ s • (Complex.I * c s)) s := by
    intro s
    have h1 := ((hφd s).ofReal_comp.mul_const Complex.I).cexp
    have h2 : c = fun s => Complex.exp ((φ s : ℂ) * Complex.I) := funext hcφ
    rw [h2]
    refine h1.congr_deriv ?_
    simp only [Complex.real_smul]; ring
  -- radial and tangential derivatives
  set A : ℝ → V 1 := fun s => fderiv ℝ e (c s) (c s) with hA
  set B : ℝ → V 1 := fun s => fderiv ℝ e (c s) (Complex.I * c s) with hB
  set a : ℝ → ℝ := fun s => liouville (e (c s)) (A s) with ha
  set b : ℝ → ℝ := fun s => liouville (e (c s)) (B s) with hb
  have hb0 : ∀ s, 0 < b s := fun s => hpos _ (hcs s)
  set X : ℝ → R4 := fun s => hamiltonianVectorField H₀ (P.x (P.T * s)) with hX
  have hvel : ∀ s, deriv φ s • B s = P.T • ofR4 (X s) := by
    intro s
    have h1 : HasDerivAt (fun s => e (c s)) (deriv φ s • B s) s := by
      have := (heC.differentiable (by simp) (c s)).hasFDerivAt.comp_hasDerivAt s (hcd s)
      rwa [map_smul] at this
    have h2 : HasDerivAt (fun s => ofR4 (P.x (P.T * s))) (P.T • ofR4 (X s)) s := by
      have h3 : HasDerivAt (fun s : ℝ => P.T * s) P.T s := by
        simpa using (hasDerivAt_id s).const_mul P.T
      have h4 := (P.trajectory.1 (P.T * s)).scomp s h3
      have h5 := slfmL'.hasFDerivAt.comp_hasDerivAt s h4
      rw [map_smul] at h5
      exact h5
    rw [← funext hec] at h2
    exact h1.unique h2
  set ℓ : ℝ → ℝ := fun s => liouvilleForm (P.x (P.T * s)) (X s) with hℓ
  have hℓ0 : ∀ s, 0 < ℓ s := by
    intro s
    simp only [hℓ, hX]
    rw [slfm_liouville_hvf]
    have := hH₀.2.2 _ (P.trajectory.2 (P.T * s))
    linarith
  have hsmul : ∀ (x v : V 1) (r : ℝ), liouville x (r • v) = r * liouville x v := by
    intro x v r
    have := slfm_liouville_lin x v v r 0
    simpa using this
  have hbl : ∀ s, deriv φ s * b s = P.T * ℓ s := by
    intro s
    have h1 := congrArg (liouville (e (c s))) (hvel s)
    rw [hsmul, hsmul] at h1
    rw [hec s, liouville_ofR4_ofR4, ← hec s] at h1
    exact h1
  have hφ' : ∀ s, 0 < deriv φ s := by
    intro s
    have h1 : 0 < deriv φ s * b s := by rw [hbl]; exact mul_pos P.T_pos (hℓ0 s)
    exact (mul_pos_iff_of_pos_right (hb0 s)).1 h1
  have hkφ : kφ = 1 := by
    refine slfm_degree φ hφC.continuous (strictMono_of_deriv_pos hφ') kφ hφper ?_
    intro s hs0 hs1 h
    rw [← hcφ, ← hcφ] at h
    have h1 : ofR4 (P.x (P.T * s)) = ofR4 (P.x (P.T * 0)) := by rw [← hec, ← hec, h]
    have h2 : P.x (P.T * s) = P.x 0 := by
      have := congrArg toR4 h1; rw [mul_zero] at this; exact this
    exact hP (P.T * s) (mul_pos P.T_pos hs0) (by nlinarith [P.T_pos]) h2
  -- the conormal
  set ν : ℝ → V 1 := fun s => A s - (a s / b s) • B s with hν
  have hN : ∀ s, fderiv ℝ E (u s) (u s) - (liouvilleForm (P.x (P.T * s)) (fderiv ℝ E (u s) (u s)) /
      liouvilleForm (P.x (P.T * s)) (X s)) • X s = toR4 (ν s) := by
    intro s
    have h1 : liouvilleForm (P.x (P.T * s)) (fderiv ℝ E (u s) (u s)) = a s := by
      rw [hEd, ← liouville_ofR4_ofR4, ← hec]; rfl
    have h2 : ofR4 (X s) = (deriv φ s / P.T) • B s := by
      have h3 := P.T_pos.ne'
      rw [div_eq_inv_mul, mul_smul, hvel, smul_smul, inv_mul_cancel₀ h3, one_smul]
    have h4 : a s / ℓ s * (deriv φ s / P.T) = a s / b s := by
      have h5 := P.T_pos.ne'
      have h6 := (hℓ0 s).ne'
      have h7 := (hb0 s).ne'
      field_simp
      linear_combination (a s) * hbl s
    rw [h1, hEd]
    apply congrArg toR4 (a₁ := A s - (a s / ℓ s) • ofR4 (X s))
    rw [h2, smul_smul, h4]
  have hVc : ∀ s, fderiv ℝ e (c s) (charField e (c s)) = b s • ν s := by
    intro s
    have hdecv : ∀ v, fderiv ℝ e (c s) v = v.re • ds e (c s) + v.im • dt e (c s) := by
      intro v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]; rfl
    have hn2 : (c s).re ^ 2 + (c s).im ^ 2 = 1 := by
      have := Complex.sq_norm (c s)
      rw [hcn, Complex.normSq_apply] at this; nlinarith
    have ha' : a s = (c s).re * liouville (e (c s)) (ds e (c s)) +
        (c s).im * liouville (e (c s)) (dt e (c s)) := by
      simp only [ha, hA]; rw [hdecv, slfm_liouville_lin]
    have hb' : b s = -(c s).im * liouville (e (c s)) (ds e (c s)) +
        (c s).re * liouville (e (c s)) (dt e (c s)) := by
      simp only [hb, hB]; rw [hdecv, slfm_liouville_lin]; simp
    have hV : charField e (c s) = b s • c s - a s • (Complex.I * c s) := by
      apply Complex.ext
      · simp only [charField, Complex.sub_re, Complex.smul_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, smul_eq_mul]
        rw [ha', hb']
        linear_combination (-(liouville (e (c s)) (dt e (c s)))) * hn2
      · simp only [charField, Complex.sub_im, Complex.smul_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, smul_eq_mul]
        rw [ha', hb']
        linear_combination (liouville (e (c s)) (ds e (c s))) * hn2
    rw [hV, map_sub, map_smul, map_smul]
    simp only [hν, smul_sub, smul_smul]
    rw [mul_div_cancel₀ _ (hb0 s).ne']
  -- winding number of the characteristic direction along `c`
  set K : ℤ := ∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
      ((SignType.sign (charDet e z) : SignType) : ℤ) with hK
  have hbd0 : ∀ z ∈ sphere (0 : ℂ) 1, charField e z ≠ 0 := by
    intro z hz h
    have h1 := hpos z hz
    have h2 : fderiv ℝ e z (Complex.I * z) = (Complex.I * z).re • ds e z +
        (Complex.I * z).im • dt e z := by
      have hv : Complex.I * z = (Complex.I * z).re • (1 : ℂ) + (Complex.I * z).im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]; rfl
    have h3 : liouville (e z) (dt e z) = 0 := by
      have := congrArg Complex.re h; simpa [charField] using this
    have h4 : liouville (e z) (ds e z) = 0 := by
      have := congrArg Complex.im h; simpa [charField] using this
    rw [h2, slfm_liouville_lin, h3, h4] at h1
    simp at h1
  have hG := hasLoopWind_xiCoordC_charField_eq_sum H hH e ρ he hbd0 Z hZ' hZ hdet
  rw [← hK] at hG
  have hGc := hasLoopWind_comp_of_map_add_one hG (fun s => φ s / (2 * π))
    (hφC.continuous.div_const _) (by
      intro s
      have := Real.pi_pos.ne'
      simp only [hφper, hkφ]
      push_cast
      field_simp)
  have hψ : ∀ s, ccwLoop 1 (φ s / (2 * π)) = c s := by
    intro s
    have := Real.pi_pos.ne'
    rw [hcφ]
    unfold ccwLoop
    rw [show 2 * π * (φ s / (2 * π)) = φ s by field_simp]
    simp
  simp only [hψ] at hGc
  -- the coordinates of the conormal
  set w : ℝ → ℂ := fun s => xiCoordC H (e (c s)) (ν s) with hw
  have hGw : ∀ s, xiCoordC H (e (c s)) (fderiv ℝ e (c s) (charField e (c s))) = (b s : ℂ) * w s := by
    intro s
    have := slfm_xiCoordC_lin H (e (c s)) (ν s) (ν s) (b s) 0
    rw [hVc]; simpa using this
  have hw0 : ∀ s, w s ≠ 0 := by
    intro s h
    refine hGc.2.2.1 s ?_
    show xiCoordC H (e (c s)) (fderiv ℝ e (c s) (charField e (c s))) = 0
    rw [hGw, h, mul_zero]
  have hwper : ∀ s, w (s + 1) = w s := by
    intro s; simp only [hw, hν, ha, hb, hA, hB, hcper]
  have hdH : ∀ s, 0 < fderiv ℝ H (e (c s)) (e (c s)) := fun s => hH.2.2 _ (hmaps (hcb s))
  have hecC : ContDiff ℝ ∞ (fun s => e (c s)) := heC.comp hcC
  have hDe : ContDiff ℝ ∞ (fun s => fderiv ℝ e (c s)) :=
    (heC.fderiv_right (m := ∞) (by simp)).comp hcC
  have hAC : ContDiff ℝ ∞ A := hDe.clm_apply hcC
  have hBC : ContDiff ℝ ∞ B := hDe.clm_apply (contDiff_const.mul hcC)
  have hlC : ∀ Y : ℝ → V 1, ContDiff ℝ ∞ Y → ContDiff ℝ ∞ (fun s => liouville (e (c s)) (Y s)) := by
    intro Y hY
    simp only [liouville, slfm_omega]
    exact (slfm_omega_smooth (slfmL.contDiff.comp hecC) (slfmL.contDiff.comp hY)).div_const 2
  have hνC : ContDiff ℝ ∞ ν :=
    hAC.sub (((hlC A hAC).div (hlC B hBC) fun s => (hb0 s).ne').smul hBC)
  obtain ⟨hZ1, hZ2, -⟩ := xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1
  have hZ1c : ContDiff ℝ ∞ (fun s => xiFrame1 (fun z => H (ofR4 z)) (toR4 (e (c s)))) :=
    slfmL.contDiff.comp (hZ1.comp_contDiff hecC hdH)
  have hZ2c : ContDiff ℝ ∞ (fun s => xiFrame2 (fun z => H (ofR4 z)) (toR4 (e (c s)))) :=
    slfmL.contDiff.comp (hZ2.comp_contDiff hecC hdH)
  have hwC : ContDiff ℝ ∞ w := by
    have h1 := slfm_omega_smooth (slfmL.contDiff.comp hνC) hZ2c
    have h2 := slfm_omega_smooth hZ1c (slfmL.contDiff.comp hνC)
    have h3 := (Complex.ofRealCLM.contDiff.comp h1).add
      ((Complex.ofRealCLM.contDiff.comp h2).mul (contDiff_const (c := Complex.I)))
    convert h3 using 1
    funext s
    apply Complex.ext <;> simp [hw, xiCoordC, HryniewiczCriterion.xiCoords] <;> try rfl
  obtain ⟨θ, k, hθC, hθper, hθpol, hwk⟩ := exists_contDiff_polar_of_periodic w hwC hwper hw0
  have hwK : HasLoopWind w K := by
    refine hasLoopWind_of_re_conj_mul_pos hGc hwC.continuous hwper fun s => ?_
    rw [hGw]
    have h1 : starRingEnd ℂ ((b s : ℂ) * w s) * w s = ((b s * Complex.normSq (w s) : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (starRingEnd ℂ (w s)), Complex.mul_conj]
      push_cast; rfl
    rw [h1, Complex.ofReal_re]
    exact mul_pos (hb0 s) (Complex.normSq_pos.2 (hw0 s))
  have hkK : k = K := hasLoopWind_unique hwk hwK
  -- the conormal in polar form
  have hνxi : ∀ s, IsInXi H (e (c s)) (ν s) := by
    intro s
    constructor
    · simp only [hν]
      have := slfm_liouville_lin (e (c s)) (A s) (B s) 1 (-(a s / b s))
      rw [one_smul, neg_smul, ← sub_eq_add_neg] at this
      rw [this]
      change 1 * a s + -(a s / b s) * b s = 0
      have h7 := (hb0 s).ne'
      field_simp; ring
    · have htan : ∀ v, fderiv ℝ H (e (c s)) (fderiv ℝ e (c s) v) = 0 := by
        intro v
        have hloc : (fun z => H (e z)) =ᶠ[𝓝 (c s)] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (hcb s)) fun y hy => hmaps hy
        have h1 : fderiv ℝ (fun z => H (e z)) (c s) = 0 := by
          rw [hloc.fderiv_eq (𝕜 := ℝ)]; simp
        have h2 : fderiv ℝ (fun z => H (e z)) (c s) =
            (fderiv ℝ H (e (c s))).comp (fderiv ℝ e (c s)) :=
          fderiv_comp _ (hH.1.differentiable (by simp) _) (heC.differentiable (by simp) _)
        have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (h2.symm.trans h1)
        simpa using this
      simp only [hν, hA, hB, map_sub, map_smul, htan, smul_zero, sub_zero]
  have hpolar : ∀ s, toR4 (ν s) = ‖w s‖ • (Real.cos (θ s) • xiFrame1 H₀ (P.x (P.T * s)) +
      Real.sin (θ s) • xiFrame2 H₀ (P.x (P.T * s))) := by
    intro s
    have h1 := congrArg toR4 (eq_xiCoordC_smul_xiFrame H hH (hmaps (hcb s)) (hνxi s))
    have hre : (w s).re = ‖w s‖ * Real.cos (θ s) := by
      have := congrArg Complex.re (hθpol s)
      rwa [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    have him : (w s).im = ‖w s‖ * Real.sin (θ s) := by
      have := congrArg Complex.im (hθpol s)
      rwa [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    rw [h1, hHH]
    change (w s).re • xiFrame1 H₀ (toR4 (e (c s))) + (w s).im • xiFrame2 H₀ (toR4 (e (c s))) = _
    have h2 : toR4 (e (c s)) = P.x (P.T * s) := heu s
    rw [h2, hre, him, smul_add, smul_smul, smul_smul]
  have hsl' : HasSelfLinkingNumber H₀ P (0 - k) := by
    refine HryniewiczCriterion.selfLinking_eq_sub_of_pushOff_winding H₀ hH₀ P hP (fun s => ‖w s‖) θ
      (hwC.norm ℝ hw0) hθC (fun s => norm_pos_iff.2 (hw0 s)) (fun s => by simp only [hwper]) k
      hθper 0 ?_
    obtain ⟨ε₀, hε₀, h⟩ := hlink
    refine ⟨ε₀, hε₀, fun ε h1 h2 => ?_⟩
    have h3 := h ε h1 h2
    have h4 : ∀ s, fderiv ℝ E (u s) (u s) - (liouvilleForm (P.x (P.T * s)) (fderiv ℝ E (u s) (u s)) /
        liouvilleForm (P.x (P.T * s)) (hamiltonianVectorField H₀ (P.x (P.T * s)))) •
          hamiltonianVectorField H₀ (P.x (P.T * s)) =
        ‖w s‖ • (Real.cos (θ s) • xiFrame1 H₀ (P.x (P.T * s)) +
          Real.sin (θ s) • xiFrame2 H₀ (P.x (P.T * s))) := fun s => (hN s).trans (hpolar s)
    simp only [h4] at h3
    exact h3
  rw [slfm_unique hsl hsl', hkK, zero_sub]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (n : ℤ) (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P n) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ →
    ∀ Z : Finset ℂ, (Z : Set ℂ) ⊆ closedBall 0 1 →
    (∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z) → (∀ z ∈ Z, charDet e z ≠ 0) →
    n = -∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
      ((SignType.sign (charDet e z) : SignType) : ℤ) :=
  by intro H e ρ hsd Z hZ' hZ hdet; exact slfm_main H₀ hH₀ P hP n hsl H rfl e ρ hsd Z hZ' hZ hdet

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight sphere II), (3.2). Let `P` be a prime periodic orbit with self-linking number
`n`, and let `e` be a spanning disk of its image whose zeros in the closed unit disk are nondegenerate. Then
`n` is minus the sum over the zeros of the sign of the zero times its index. -/
theorem selfLinking_eq_neg_sum_sign (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (n : ℤ) (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P n) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ →
    ∀ Z : Finset ℂ, (Z : Set ℂ) ⊆ closedBall 0 1 →
    (∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z) → (∀ z ∈ Z, charDet e z ≠ 0) →
    n = -∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
      ((SignType.sign (charDet e z) : SignType) : ℤ) := by
  first
  | exact _root_.solution H₀ hH₀ P hP n hsl
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
