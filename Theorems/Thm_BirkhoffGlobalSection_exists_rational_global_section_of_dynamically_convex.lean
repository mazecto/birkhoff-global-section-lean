import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_geometry
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_smoothAt_of_secondCollisionFree
import Theorems.Thm_BirkhoffGlobalSection_left_component_ray_exists
import Theorems.Thm_BirkhoffGlobalSection_left_component_ray_unique_scale
import Theorems.Thm_BirkhoffGlobalSection_left_component_radial_norm_positive
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos
import Theorems.Thm_BirkhoffGlobalSection_antipodal_trajectory_double_lift_is_double_cover
import Theorems.Thm_BirkhoffGlobalSection_lifted_rational_page_descends
import Theorems.Thm_BirkhoffGlobalSection_isDynamicallyConvexOn_congr
import Theorems.Thm_HryniewiczCriterion_isDynamicallyConvex_of_isDynamicallyConvexOn
import Theorems.Thm_StarShapedLevel_exists_contDiff_even_eventuallyEq_add_one
import Theorems.Thm_BirkhoffGlobalSection_exists_unknotted_retrograde_trajectory
import Theorems.Thm_HryniewiczCriterion_exists_antipodal_disk_section
import Mathlib

section




namespace BirkhoffGlobalSection

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace T116

private abbrev R4 := HryniewiczCriterion.R4

private def toR : Phase ≃L[ℝ] R4 where
  toFun s := ![s 2, s 0, s 3, s 1]
  invFun y := ![y 1, y 3, y 0, y 2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 2
    · exact continuous_apply 0
    · exact continuous_apply 3
    · exact continuous_apply 1
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 1
    · exact continuous_apply 3
    · exact continuous_apply 0
    · exact continuous_apply 2

private theorem toR_apply (s : Phase) : toR s = ![s 2, s 0, s 3, s 1] := rfl
private theorem symm_apply (y : R4) : toR.symm y = ![y 1, y 3, y 0, y 2] := rfl

private theorem fderiv_eq (F : Phase → ℝ) (y v : Phase) :
    fderiv ℝ F y v = v 0 * partialDerivative F y 0 + v 1 * partialDerivative F y 1 +
      v 2 * partialDerivative F y 2 + v 3 * partialDerivative F y 3 := by
  have h : v = v 0 • coordinateVector 0 + v 1 • coordinateVector 1 + v 2 • coordinateVector 2
      + v 3 • coordinateVector 3 := by
    ext i; fin_cases i <;> simp [coordinateVector]
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul, partialDerivative]

/-- The Hamiltonian field of `G ∘ toR⁻¹`. -/
private theorem hvf (G : Phase → ℝ) (hG : Differentiable ℝ G) (y : R4) :
    HryniewiczCriterion.hamiltonianVectorField (fun y => G (toR.symm y)) y =
      toR (hamiltonianVectorField G (toR.symm y)) := by
  have h1 : fderiv ℝ (fun y => G (toR.symm y)) y =
      (fderiv ℝ G (toR.symm y)).comp (toR.symm : R4 →L[ℝ] Phase) :=
    ((hG (toR.symm y)).hasFDerivAt.comp y toR.symm.hasFDerivAt).fderiv
  have h2 : ∀ i, HryniewiczCriterion.partialDeriv (fun y => G (toR.symm y)) y i =
      fderiv ℝ G (toR.symm y) (toR.symm (Pi.single i 1)) := by
    intro i; rw [HryniewiczCriterion.partialDeriv, h1]; rfl
  simp only [HryniewiczCriterion.hamiltonianVectorField, h2, fderiv_eq]
  ext i
  fin_cases i <;> simp [toR_apply, symm_apply, hamiltonianVectorField]

private theorem partial_congr {F G : Phase → ℝ} {x : Phase} (h : F =ᶠ[𝓝 x] fun y => G y + 1) :
    fderiv ℝ F x = fderiv ℝ G x := by
  rw [h.fderiv_eq, fderiv_add_const]

private theorem hvf_congr {F G : Phase → ℝ} {x : Phase} (h : F =ᶠ[𝓝 x] fun y => G y + 1) :
    hamiltonianVectorField F x = hamiltonianVectorField G x := by
  simp only [hamiltonianVectorField, partialDerivative, partial_congr h]

private theorem euclid_toR (s : Phase) :
    HryniewiczCriterion.euclidNorm (toR s) = Real.sqrt (zNormSq s + wNormSq s) := by
  rw [HryniewiczCriterion.euclidNorm]; congr 1
  simp [HryniewiczCriterion.dot4, Fin.sum_univ_four, toR_apply, zNormSq, wNormSq]; ring

private theorem radial_toR (s : Phase) :
    HryniewiczCriterion.radialNormalize (toR s) = toR (radialNormalize s) := by
  rw [HryniewiczCriterion.radialNormalize, euclid_toR, radialNormalize, map_smul]

private theorem liou_toR (s v : Phase) :
    HryniewiczCriterion.liouvilleForm (toR s) (toR v) = phaseRadialContact s v := by
  simp [HryniewiczCriterion.liouvilleForm, toR_apply, phaseRadialContact, phaseSymplecticForm]
  ring

end T116

open T116

private theorem lifted_page_aux (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (hdc : IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c))
    (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) (δ : AntipodalPeriodicTrajectory φ)
    (hknot : ∀ H : HryniewiczCriterion.R4 → ℝ, HryniewiczCriterion.IsStrictlyStarShapedLevel H →
        (∀ s : Phase, H ![s 2, s 0, s 3, s 1] = 1 ↔ s ∈ leftEnergyComponent μ c) →
        ∀ P : HryniewiczCriterion.PeriodicOrbit H, P.IsPrime →
          P.image = (fun s : Phase => ![s 2, s 0, s 3, s 1]) ''
            orbitSet (antipodalTrajectoryDoubleLift φ hanti δ) →
          HryniewiczCriterion.IsUnknotted H P ∧
            HryniewiczCriterion.HasSelfLinkingNumber H P (-1)) :
    Nonempty (LiftedRationalPage φ (antipodalTrajectoryDoubleLift φ hanti δ)) := by
  have hstar := left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc
  have hgeom := left_energy_component_geometry μ c hμ0 hμ1 hc
  set γ := antipodalTrajectoryDoubleLift φ hanti δ with hγ
  obtain ⟨hsimple, hhalf⟩ :=
    antipodal_trajectory_double_lift_is_double_cover φ hanti hgeom.2.2.2.1 δ
  rw [← hγ] at hsimple hhalf
  set K := leviCivitaHamiltonian μ c with hK
  set S := leftEnergyComponent μ c with hSdef
  have hSreg : S ⊆ regularEnergyLocus μ c := connectedComponentIn_subset _ _
  have hnpos := left_component_radial_norm_positive μ c hμ0 hμ1 hc
  have hcomp := hgeom.1
  -- rays
  have hray : ∀ u : Phase, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ r • u ∈ S := by
    intro u hu
    have hq : 0 < zNormSq u + wNormSq u := by
      have h0 : 0 ≤ zNormSq u + wNormSq u := by simp only [zNormSq, wNormSq]; positivity
      refine lt_of_le_of_ne h0 fun h => hu ?_
      simp only [zNormSq, wNormSq] at h
      ext i
      have a0 := sq_nonneg (u 0)
      have a1 := sq_nonneg (u 1)
      have a2 := sq_nonneg (u 2)
      have a3 := sq_nonneg (u 3)
      fin_cases i
      · exact pow_eq_zero_iff two_ne_zero |>.1 (show u 0 ^ 2 = 0 by linarith)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (show u 1 ^ 2 = 0 by linarith)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (show u 2 ^ 2 = 0 by linarith)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (show u 3 ^ 2 = 0 by linarith)
    set n := Real.sqrt (zNormSq u + wNormSq u) with hn
    have hnp : 0 < n := Real.sqrt_pos.2 hq
    have hx : radialNormalize u ∈ unitThreeSphere := by
      show zNormSq (n⁻¹ • u) + wNormSq (n⁻¹ • u) = 1
      have : zNormSq (n⁻¹ • u) + wNormSq (n⁻¹ • u) = n⁻¹ ^ 2 * (zNormSq u + wNormSq u) := by
        simp [zNormSq, wNormSq]; ring
      rw [this, inv_pow, hn, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
    have hfun : ∀ r : ℝ, (fun i : Fin 4 => r * radialNormalize u i) = (r * n⁻¹) • u := by
      intro r; ext i; simp [radialNormalize, ← hn]; ring
    obtain ⟨r, hr, hrS⟩ := left_component_ray_exists μ c hμ0 hμ1 hc _ hx
    rw [hfun] at hrS
    refine ⟨r * n⁻¹, ⟨by positivity, hrS⟩, ?_⟩
    rintro t ⟨ht, htS⟩
    have e : t = (t * n) * n⁻¹ := by field_simp
    have := left_component_ray_unique_scale μ c hμ0 hμ1 hc _ hx (t * n) r (by positivity) hr
      (by rw [hfun, ← e]; exact htS) (by rw [hfun]; exact hrS)
    rw [← this, ← e]
  have hUo : IsOpen {s : Phase | 0 < secondCollisionDistanceSq s} := by
    have h0 : Continuous fun s : Phase => s 0 := continuous_apply 0
    have h1 : Continuous fun s : Phase => s 1 := continuous_apply 1
    have : Continuous secondCollisionDistanceSq := by
      unfold secondCollisionDistanceSq; fun_prop
    exact isOpen_lt continuous_const this
  have hKe : ∀ s, K (-s) = K s := by
    intro s
    simp only [hK, leviCivitaHamiltonian, wNormSq, zNormSq, secondCollisionDistanceSq, Pi.neg_apply]
    have e1 : (2 * ((-s 0) ^ 2 - (-s 1) ^ 2) - 1) ^ 2 + (4 * -s 0 * -s 1) ^ 2 =
      (2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2 := by ring
    rw [e1, neg_sq, neg_sq, neg_sq, neg_sq]; ring
  obtain ⟨G, hGs, hGev, hG1, hGe⟩ := StarShapedLevel.exists_contDiff_even_eventuallyEq_add_one K
    {s | 0 < secondCollisionDistanceSq s} S hUo
    (fun s hs => (leviCivita_smoothAt_of_secondCollisionFree μ c s hs).contDiffWithinAt)
    (fun s hs => (hSreg hs).2) hcomp
    (fun h => by have := hnpos 0 h; simp [zNormSq, wNormSq] at this) hray
    (fun s hs => (hSreg hs).1) hstar hKe (fun s hs => (hgeom.2.2.1 s).1 hs)
  have hGd : Differentiable ℝ G := hGs.differentiable (by simp)
  let H : R4 → ℝ := fun y => G (toR.symm y)
  have hHt : ∀ s, H (toR s) = G s := fun s => by simp only [H, toR.symm_apply_apply]
  have hStar : HryniewiczCriterion.IsStrictlyStarShapedLevel H := by
    refine ⟨hGs.comp toR.symm.contDiff, fun u hu => ?_, fun x hx => ?_⟩
    · have := hray (toR.symm u) (fun h => hu (by simpa using congrArg toR h))
      simpa only [H, map_smul, hG1] using this
    · have hx' : toR.symm x ∈ S := (hG1 _).1 hx
      have h1 : fderiv ℝ H x = (fderiv ℝ G (toR.symm x)).comp (toR.symm : R4 →L[ℝ] Phase) :=
        ((hGd (toR.symm x)).hasFDerivAt.comp x toR.symm.hasFDerivAt).fderiv
      rw [h1, partial_congr (hGe _ hx')]
      exact hstar _ hx'
  have hDC : HryniewiczCriterion.IsDynamicallyConvex H := by
    refine HryniewiczCriterion.isDynamicallyConvex_of_isDynamicallyConvexOn H hStar ?_
    have e1 : (fun s : Phase => H ![s 2, s 0, s 3, s 1]) = G := funext hHt
    have e2 : {s : Phase | H ![s 2, s 0, s 3, s 1] = 1} = S := by
      ext s; exact (show H (toR s) = 1 ↔ _ by rw [hHt, hG1])
    rw [e1, e2]
    exact isDynamicallyConvexOn_congr hGe hdc
  -- trajectories
  have hfl : ∀ (s : LeftEnergyState μ c) (t : ℝ), HasDerivAt
      (fun t : ℝ => ((φ t s : LeftEnergyState μ c) : Phase))
      (hamiltonianVectorField K ((φ t s : LeftEnergyState μ c) : Phase)) t := by
    intro s t
    have h1 := hφ (φ t s)
    have h2 : HasDerivAt (fun r : ℝ => r - t) 1 t := (hasDerivAt_id t).sub_const t
    have h3 := h1.scomp_of_eq t h2 (by simp)
    rw [one_smul] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    show _ = ((φ (r - t) (φ t s) : LeftEnergyState μ c) : Phase)
    rw [← φ.map_add, sub_add_cancel]
  have htraj : ∀ s : LeftEnergyState μ c, HryniewiczCriterion.IsTrajectory H
      (fun t => toR ((φ t s : LeftEnergyState μ c) : Phase)) := by
    intro s
    refine ⟨fun t => ?_, fun t => by rw [hHt, hG1]; exact (φ t s).2⟩
    rw [hvf G hGd, toR.symm_apply_apply, hvf_congr (hGe _ (φ t s).2)]
    exact toR.hasFDerivAt.comp_hasDerivAt t (hfl s t)
  let P : HryniewiczCriterion.PeriodicOrbit H :=
    { x := fun t => toR ((φ t γ.point : LeftEnergyState μ c) : Phase)
      T := γ.period
      T_pos := γ.period_pos
      trajectory := htraj γ.point
      periodic := fun t => by rw [φ.map_add, γ.closed] }
  have hPp : P.IsPrime := by
    intro t h0 h1 h
    refine hsimple t h0 h1 (Subtype.ext ?_)
    have := toR.injective h
    rwa [φ.map_zero_apply] at this
  have himg : P.image = toR '' orbitSet γ := by
    rw [HryniewiczCriterion.PeriodicOrbit.image, orbitSet, ← range_comp]; rfl
  have hsym : ∀ t, P.x (t + P.T / 2) = -P.x t := by
    intro t
    show toR ((φ (t + γ.period / 2) γ.point : LeftEnergyState μ c) : Phase) = _
    rw [φ.map_add, hanti t γ.point _ hhalf, map_neg]
  have hHe : ∀ x, H (-x) = H x := fun x => by simp only [H, map_neg, hGev]
  obtain ⟨hunk, hsl⟩ := hknot H hStar (fun s => (show H (toR s) = 1 ↔ _ by rw [hHt, hG1])) P hPp himg
  obtain ⟨e, ⟨⟨hes, hei, hed⟩, heS, heb, het, her⟩, hea⟩ :=
    HryniewiczCriterion.exists_antipodal_disk_section H hStar hHe hDC P hPp hsym hunk hsl
  have hpS : ∀ u ∈ closedUnitDisk, toR.symm (e u) ∈ S := fun u hu =>
    (hG1 _).1 (heS ⟨u, hu, rfl⟩)
  have hoc : ∀ u ∈ openUnitDisk, u ∈ closedUnitDisk := fun u hu => le_of_lt (show planeNormSq u < 1 from hu)
  have hfd : ∀ u, fderiv ℝ (fun u => toR.symm (e u)) u =
      (toR.symm : R4 →L[ℝ] Phase).comp (fderiv ℝ e u) := fun u =>
    (toR.symm.hasFDerivAt.comp u (hes.differentiable (by simp) u).hasFDerivAt).fderiv
  have hbd : (fun u => toR.symm (e u)) '' unitCircle = orbitSet γ := by
    have : (fun u => toR.symm (e u)) '' unitCircle = toR.symm '' (e '' unitCircle) :=
      (image_image _ _ _).symm
    rw [this]
    have h2 : e '' unitCircle = P.image := heb
    rw [h2, himg, image_image]; simp
  exact ⟨{
    page := fun u => toR.symm (e u)
    mapsTo := hpS
    smooth := fun u _ => (toR.symm.contDiff.comp hes).contDiffAt
    injective := fun u hu v hv h => hei hu hv (toR.symm.injective h)
    immersion := fun u hu => by rw [hfd]; exact toR.symm.injective.comp (hed u hu)
    transverse := fun u hu => by
      rintro ⟨v, hv⟩
      refine het u hu ⟨v, ?_⟩
      rw [hfd] at hv
      rw [hvf G hGd, hvf_congr (hGe _ (hpS u (hoc u hu))), ← hv]
      simp
    boundary := hbd
    antipodal_fibers := fun u hu v hv => by
      rw [← map_neg, toR.symm.injective.eq_iff]; exact hea u hu v hv
    returns := fun s hs => by
      have hinv : ∀ t, ((φ t s : LeftEnergyState μ c) : Phase) ∉ orbitSet γ := by
        rintro t ⟨r, hr⟩
        apply hs
        refine ⟨-t + r, ?_⟩
        have h1 : φ r γ.point = φ t s := Subtype.ext hr
        show ((φ (-t + r) γ.point : LeftEnergyState μ c) : Phase) = s
        rw [φ.map_add, h1, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
      have hopen : ∀ t, toR ((φ t s : LeftEnergyState μ c) : Phase) ∈
          e '' HryniewiczCriterion.closedUnitDisk →
          ((φ t s : LeftEnergyState μ c) : Phase) ∈ (fun u => toR.symm (e u)) '' openUnitDisk := by
        rintro t ⟨u, hu, he⟩
        have he' : toR.symm (e u) = ((φ t s : LeftEnergyState μ c) : Phase) := by
          rw [he, toR.symm_apply_apply]
        refine ⟨u, lt_of_le_of_ne (show planeNormSq u ≤ 1 from hu) fun h => hinv t ?_, he'⟩
        rw [← hbd]; exact ⟨u, h, he'⟩
      have h0 : (fun t => toR ((φ t s : LeftEnergyState μ c) : Phase)) 0 ∉ P.image := by
        rw [himg]
        rintro ⟨v, hv, he⟩
        have := toR.injective he
        exact hinv 0 (this ▸ hv)
      refine ⟨fun R => ?_, fun R => ?_⟩
      · obtain ⟨t, ht, hm⟩ := (her _ (htraj s) h0 R).1
        obtain ⟨u, hu, he⟩ := hopen t hm
        exact ⟨t, ht, u, hu, Or.inl he.symm⟩
      · obtain ⟨t, ht, hm⟩ := (her _ (htraj s) h0 R).2
        obtain ⟨u, hu, he⟩ := hopen t hm
        exact ⟨t, ht, u, hu, Or.inl he.symm⟩ }⟩

private theorem exists_rational_global_section_aux (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (hdc : IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c))
    (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ,
      IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
        RationalDiskLikeGlobalSurfaceOfSection φ hanti
          (antipodalTrajectoryDoubleLift φ hanti δ) := by 
  obtain ⟨δ, hδ, hk⟩ := exists_unknotted_retrograde_trajectory μ c hμ0 hμ1 hc φ hφ hanti
  obtain ⟨P⟩ := lifted_page_aux μ c hμ0 hμ1 hc hdc φ hφ hanti δ hk
  have hg := left_energy_component_geometry μ c hμ0 hμ1 hc
  exact ⟨δ, hδ, lifted_rational_page_descends φ hanti hg.2.2.1 hg.2.2.2.1 _
    (antipodal_trajectory_double_lift_is_double_cover φ hanti hg.2.2.2.1 δ) P⟩

end

end BirkhoffGlobalSection

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (hdc : IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c))
    (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ,
      IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
        RationalDiskLikeGlobalSurfaceOfSection φ hanti
          (antipodalTrajectoryDoubleLift φ hanti δ) :=
  exists_rational_global_section_aux μ c hμ0 hμ1 hc hdc φ hφ hanti

end

namespace BirkhoffGlobalSection

/-- Retrograde rational sections under dynamical convexity. Let `0 < μ < 1` and let the energy be below
the first critical value. If the Levi-Civita flow on the selected component is dynamically convex, then
there is a geometric Birkhoff retrograde trajectory whose closed double lift binds a rational disk-like
global surface of section in the antipodal quotient. -/
theorem exists_rational_global_section_of_dynamically_convex (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (hdc : IsDynamicallyConvexOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c))
    (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ,
      IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
        RationalDiskLikeGlobalSurfaceOfSection φ hanti
          (antipodalTrajectoryDoubleLift φ hanti δ) := by
  first
  | exact _root_.solution μ c hμ0 hμ1 hc hdc φ hφ hanti
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
