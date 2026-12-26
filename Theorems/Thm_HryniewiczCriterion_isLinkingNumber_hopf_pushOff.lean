import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_HryniewiczCriterion_strictly_convex_isDynamicallyConvex
import Theorems.Thm_HryniewiczCriterion_unknotted_selfLinking_of_bounds_global_section
import Theorems.Thm_HryniewiczCriterion_ellipsoid_axes_bind_adapted_open_books

section




namespace HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BHCC

private theorem Q2_smul (a : ℝ) (y : R4) : quatQ2 (a • y) = a • quatQ2 y := by
  ext i; fin_cases i <;> simp [quatQ2]

private theorem Q2_contDiff : ContDiff ℝ ∞ quatQ2 := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact contDiff_apply ℝ ℝ 3
  · exact contDiff_apply ℝ ℝ 2
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact (contDiff_apply ℝ ℝ 0).neg

private theorem dot_pos {y : R4} (hy : y ≠ 0) : 0 < dot4 y y := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) fun h => hy ?_
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (y i)).1 h.symm i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.1 this

private theorem nrm_pos {y : R4} (hy : y ≠ 0) : 0 < euclidNorm y := Real.sqrt_pos.2 (dot_pos hy)

private theorem nrm_smul {a : ℝ} (ha : 0 < a) (y : R4) : euclidNorm (a • y) = a * euclidNorm y := by
  have : dot4 (a • y) (a • y) = a ^ 2 * dot4 y y := by
    simp only [dot4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [euclidNorm, this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, euclidNorm]

private theorem nrm_contDiff {γ : ℝ → R4} (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ s, γ s ≠ 0) :
    ContDiff ℝ ∞ (fun s => euclidNorm (γ s)) := by
  have hdot : ContDiff ℝ ∞ (fun x : R4 => dot4 x x) :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)
  exact (hdot.comp hγ).sqrt fun s => (dot_pos (h0 s)).ne'

private theorem radialNormalize_smul {a : ℝ} (ha : 0 < a) (y : R4) :
    radialNormalize (a • y) = radialNormalize y := by
  rw [radialNormalize, nrm_smul ha, smul_smul, radialNormalize]
  congr 1; field_simp

private theorem eq_smul_radialNormalize {y : R4} (hy : y ≠ 0) : y = euclidNorm y • radialNormalize y := by
  rw [radialNormalize, smul_smul, mul_inv_cancel₀ (nrm_pos hy).ne', one_smul]

private theorem ne_zero_of_liou {y v : R4} (h : 0 < liouvilleForm y v) : y ≠ 0 := by
  rintro rfl; simp [liouvilleForm] at h

private theorem liou_calc (y v : R4) (a b c : ℝ) :
    liouvilleForm (a • y) (b • y + c • v) = a * c * liouvilleForm y v := by
  simp [liouvilleForm]; ring

/-- `-1` is the linking number of `γ` with its push-off along `E`. -/
private def SL (γ E : ℝ → R4) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    IsLinkingNumber (fun s => radialNormalize (γ s)) (fun s => radialNormalize (γ s + ε • E s)) (-1)

/-! ### The round sphere -/

private def H₀ : R4 → ℝ := fun x => (x 0 ^ 2 + x 1 ^ 2) / 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2) / 1 ^ 2

private def D₀ : R4 →L[ℝ] (R4 →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ i, (2 * x i) • (ContinuousLinearMap.proj i : R4 →L[ℝ] ℝ)
      map_add' := by intro x y; ext v; simp [Fin.sum_univ_four]; ring
      map_smul' := by intro c x; ext v; simp [Fin.sum_univ_four]; ring }

private theorem D₀_apply (x v : R4) : D₀ x v = 2 * dot4 x v := by
  simp [D₀, dot4, Fin.sum_univ_four]; ring

private theorem hasFDeriv₀ (x : R4) : HasFDerivAt H₀ (D₀ x) x := by
  have hp : ∀ i : Fin 4, HasFDerivAt (𝕜 := ℝ) (fun x : R4 => x i) (ContinuousLinearMap.proj i) x :=
    fun i => hasFDerivAt_apply i x
  have h := ((((hp 0).pow 2).add ((hp 1).pow 2)).add (((hp 2).pow 2).add ((hp 3).pow 2)))
  have he : H₀ = fun x : R4 => x 0 ^ 2 + x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2) := by
    ext x; simp [H₀]
  rw [he]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [D₀_apply]; simp [dot4, Fin.sum_univ_four]; ring

private theorem fderiv₀ : fderiv ℝ H₀ = fun x => D₀ x := funext fun x => (hasFDeriv₀ x).fderiv

private theorem H₀_eq (x : R4) : H₀ x = dot4 x x := by
  simp [H₀, dot4, Fin.sum_univ_four]; ring

private theorem star₀ : IsStrictlyStarShapedLevel H₀ := by
  refine ⟨?_, ?_, ?_⟩
  · have hdot : ContDiff ℝ ∞ (fun x : R4 => dot4 x x) :=
      ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)
    exact (funext H₀_eq : H₀ = _) ▸ hdot
  · intro u hu
    have hr : ∀ r : ℝ, H₀ (r • u) = r ^ 2 * dot4 u u := by
      intro r; rw [H₀_eq]; simp [dot4, Fin.sum_univ_four]; ring
    have hd := dot_pos hu
    refine ⟨(euclidNorm u)⁻¹, ⟨inv_pos.2 (nrm_pos hu), ?_⟩, ?_⟩
    · rw [hr, inv_pow, euclidNorm, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
    · rintro r ⟨h0, h1⟩
      rw [hr] at h1
      have h2 : (r * euclidNorm u) ^ 2 = 1 := by
        rw [mul_pow, euclidNorm, Real.sq_sqrt hd.le, h1]
      have h3 : r * euclidNorm u = 1 := by
        have := mul_pos h0 (nrm_pos hu)
        nlinarith
      exact eq_inv_of_mul_eq_one_left h3
  · intro x hx
    rw [fderiv₀]; simp only [D₀_apply]; rw [← H₀_eq, hx]; norm_num

private theorem dc₀ : IsDynamicallyConvex H₀ := by
  refine strictly_convex_isDynamicallyConvex H₀ star₀ fun x _ v hv _ => ?_
  rw [fderiv₀, D₀.hasFDerivAt.fderiv, D₀_apply]
  exact mul_pos two_pos (dot_pos hv)

private theorem pd₀ (x : R4) (i : Fin 4) : partialDeriv H₀ x i = 2 * x i := by
  rw [partialDeriv, fderiv₀]; simp only [D₀_apply]
  simp [dot4, Pi.single_apply]

private def x₀ : ℝ → R4 := fun t => ![Real.cos (2 * t), Real.sin (2 * t), 0, 0]

private def P₀ : PeriodicOrbit H₀ where
  x := x₀
  T := Real.pi
  T_pos := Real.pi_pos
  trajectory := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [hasDerivAt_pi]
      have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      intro i
      fin_cases i
      · refine h2.cos.congr_deriv ?_
        show _ = -partialDeriv H₀ (x₀ t) 1
        rw [pd₀]; simp [x₀]; ring
      · refine h2.sin.congr_deriv ?_
        show _ = partialDeriv H₀ (x₀ t) 0
        rw [pd₀]; simp [x₀]; ring
      · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
        show _ = -partialDeriv H₀ (x₀ t) 3
        rw [pd₀]; simp [x₀]
      · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
        show _ = partialDeriv H₀ (x₀ t) 2
        rw [pd₀]; simp [x₀]
    · simp [H₀, x₀]
  periodic := by
    intro t
    have : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    simp only [x₀, this, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem prime₀ : P₀.IsPrime := by
  intro t h0 h1 h
  have h1 : t < Real.pi := h1
  have hc : Real.cos (2 * t) = 1 := by
    have := congrFun h 0
    simpa [P₀, x₀] using this
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
  have hpi := Real.pi_pos
  have hn' : (n : ℝ) * Real.pi = t := by linarith
  have e1 : 0 < (n : ℝ) := by
    by_contra hcon
    nlinarith
  have e2 : (n : ℝ) < 1 := by
    by_contra hcon
    nlinarith
  have e1' : 0 < n := by exact_mod_cast e1
  have e2' : n < 1 := by exact_mod_cast e2
  omega

private def hopf (s : ℝ) : R4 := ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0]

private theorem SL₀ : SL hopf (fun s => quatQ2 (hopf s)) := by
  obtain ⟨B⟩ := ellipsoid_axes_bind_adapted_open_books 1 1 one_pos one_pos P₀ prime₀
    (Or.inl (by rintro _ ⟨t, rfl⟩; exact ⟨rfl, rfl⟩))
  obtain ⟨-, ε₀, h0, h⟩ := unknotted_selfLinking_of_bounds_global_section H₀ star₀ dc₀ P₀ prime₀
    ⟨B.page 0, B.page_section 0⟩
  refine ⟨ε₀, h0, fun ε h1 h2 => ?_⟩
  have := h ε h1 h2
  have hx : ∀ s, P₀.x (P₀.T * s) = hopf s := by
    intro s
    show x₀ (Real.pi * s) = _
    have : 2 * (Real.pi * s) = 2 * Real.pi * s := by ring
    simp only [x₀, hopf, this]
  have hn : ∀ s, euclidNorm (hopf s) = 1 := by
    intro s
    have : dot4 (hopf s) (hopf s) = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      simp [dot4, Fin.sum_univ_four, hopf]; linarith
    rw [euclidNorm, this, Real.sqrt_one]
  have hZ : ∀ s, xiFrame1 H₀ (hopf s) = quatQ2 (hopf s) := by
    intro s
    have h1 : fderiv ℝ H₀ (hopf s) (quatQ2 (hopf s)) = 0 := by
      rw [fderiv₀]; simp only [D₀_apply]
      simp [dot4, Fin.sum_univ_four, hopf, quatQ2]
    rw [xiFrame1, xiFrameRaw, h1, hn]; simp
  have e1 : orbitLoop P₀ = fun s => radialNormalize (hopf s) := by
    ext1 s; simp only [orbitLoop, hx]
  have e2 : pushOffLoop H₀ P₀ ε = fun s => radialNormalize (hopf s + ε • quatQ2 (hopf s)) := by
    ext1 s; simp only [pushOffLoop, hx, hZ]
  rwa [e1, e2] at this

end BHCC

open BHCC

private theorem isLinkingNumber_hopf_pushOff_aux :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber
        (fun s => radialNormalize
          ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0])
        (fun s => radialNormalize
          (![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] +
            ε • quatQ2 ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0])) (-1) := SL₀

end

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber
        (fun s => radialNormalize
          ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0])
        (fun s => radialNormalize
          (![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] +
            ε • quatQ2 ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0])) (-1) :=
  isLinkingNumber_hopf_pushOff_aux

end

namespace HryniewiczCriterion

/-- The Hopf circle `(cos 2πs, sin 2πs, 0, 0)` in the unit sphere has linking number `-1` with its small
push-offs along `Q₂`, the first vector of the global frame of the standard contact structure. -/
theorem isLinkingNumber_hopf_pushOff :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber
        (fun s => radialNormalize
          ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0])
        (fun s => radialNormalize
          (![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] +
            ε • quatQ2 ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0])) (-1) := by
  first
  | exact _root_.solution
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
