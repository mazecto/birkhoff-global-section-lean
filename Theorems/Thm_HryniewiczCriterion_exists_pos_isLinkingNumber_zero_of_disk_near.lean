import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_of_homotopy
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_of_gaussLinkingIntegral_eq
import Theorems.Thm_HryniewiczCriterion_exists_unit_pole_off_surface_and_loop
import Theorems.Thm_HryniewiczCriterion_gaussLinkingIntegral_disk_eq_sum_small_loops

section




namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

private theorem gl_dot4_self_nonneg (u : R4) : 0 ≤ dot4 u u := by
  simp only [dot4, Fin.sum_univ_four]
  nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2),
    mul_self_nonneg (u 3)]

private theorem gl_euclidNorm_sq (u : R4) : euclidNorm u ^ 2 = dot4 u u :=
  Real.sq_sqrt (gl_dot4_self_nonneg u)

private theorem gl_dot4_self_pos {u : R4} (hu : u ≠ 0) : 0 < dot4 u u := by
  rcases (gl_dot4_self_nonneg u).lt_or_eq with h | h
  · exact h
  · exfalso; apply hu
    have h0 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by
      have := h.symm; simp only [dot4, Fin.sum_univ_four] at this; nlinarith
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2),
      sq_nonneg (u 3)]

private theorem gl_euclidNorm_pos {u : R4} (hu : u ≠ 0) : 0 < euclidNorm u :=
  Real.sqrt_pos.2 (gl_dot4_self_pos hu)

private theorem gl_dot4_comm (x y : R4) : dot4 x y = dot4 y x := by
  simp only [dot4, Fin.sum_univ_four]; ring

private theorem gl_dot4_add_left (x y v : R4) : dot4 (x + y) v = dot4 x v + dot4 y v := by
  simp only [dot4, Fin.sum_univ_four, Pi.add_apply]; ring

private theorem gl_dot4_sub_left (x y v : R4) : dot4 (x - y) v = dot4 x v - dot4 y v := by
  simp only [dot4, Fin.sum_univ_four, Pi.sub_apply]; ring

private theorem gl_dot4_smul_left (c : ℝ) (x v : R4) : dot4 (c • x) v = c * dot4 x v := by
  simp only [dot4, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

private theorem gl_dot4_sub_right (v x y : R4) : dot4 v (x - y) = dot4 v x - dot4 v y := by
  simp only [dot4, Fin.sum_univ_four, Pi.sub_apply]; ring

private theorem gl_dot4_smul_right (c : ℝ) (v x : R4) : dot4 v (c • x) = c * dot4 v x := by
  simp only [dot4, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

private theorem gl_dot4_zero_right (v : R4) : dot4 v 0 = 0 := by
  simp [dot4]

private theorem gl_eq_of_dot4_sub {x y : R4} (h : dot4 (x - y) (x - y) = 0) : x = y := by
  by_contra hne
  exact (gl_dot4_self_pos (sub_ne_zero.2 hne)).ne' h

private theorem gl_dot4_self_of_unit {y : R4} (hy : euclidNorm y = 1) : dot4 y y = 1 := by
  rw [← gl_euclidNorm_sq, hy]; norm_num

private theorem gl_eq_of_dot4_eq_one {y N : R4} (hy : dot4 y y = 1) (hN : dot4 N N = 1)
    (h : dot4 y N = 1) : y = N := by
  apply gl_eq_of_dot4_sub
  rw [gl_dot4_sub_left, gl_dot4_sub_right, gl_dot4_sub_right, gl_dot4_comm N y, hy, hN, h]
  ring

private theorem gl_contDiff_dot4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {x y : E → R4} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n fun p => dot4 (x p) (y p) := by
  have hx' := fun i => contDiff_pi.1 hx i
  have hy' := fun i => contDiff_pi.1 hy i
  simp only [dot4, Fin.sum_univ_four]
  exact ((((hx' 0).mul (hy' 0)).add ((hx' 1).mul (hy' 1))).add ((hx' 2).mul (hy' 2))).add
    ((hx' 3).mul (hy' 3))

private theorem gl_contDiff_stereo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (N : R4) {y : E → R4} (hy : ContDiff ℝ n y) (hne : ∀ p, 1 - dot4 (y p) N ≠ 0) :
    ContDiff ℝ n fun p => stereographicFrom N (y p) := by
  simp only [stereographicFrom]
  exact ((contDiff_const.sub (gl_contDiff_dot4 hy contDiff_const)).inv hne).smul
    (hy.sub ((gl_contDiff_dot4 hy contDiff_const).smul contDiff_const))

private theorem gl_stereo_dot_N {N : R4} (hN : dot4 N N = 1) (y : R4) :
    dot4 (stereographicFrom N y) N = 0 := by
  simp only [stereographicFrom, gl_dot4_smul_left, gl_dot4_sub_left, hN]; ring

private theorem gl_stereo_inv {N y : R4} (hN : dot4 N N = 1) (hy : dot4 y y = 1) (hk : dot4 y N ≠ 1) :
    y = (dot4 (stereographicFrom N y) (stereographicFrom N y) + 1)⁻¹ •
      ((2 : ℝ) • stereographicFrom N y +
        (dot4 (stereographicFrom N y) (stereographicFrom N y) - 1) • N) := by
  obtain ⟨k, hkeq⟩ : ∃ k, dot4 y N = k := ⟨_, rfl⟩
  rw [hkeq] at hk
  have h1k : 1 - k ≠ 0 := sub_ne_zero.2 (Ne.symm hk)
  have hst : stereographicFrom N y = (1 - k)⁻¹ • (y - k • N) := by
    rw [stereographicFrom, hkeq]
  have hpp : dot4 (stereographicFrom N y) (stereographicFrom N y) = (1 + k) / (1 - k) := by
    rw [hst]
    simp only [gl_dot4_smul_left, gl_dot4_smul_right, gl_dot4_sub_left,
      gl_dot4_sub_right, hy, hN, gl_dot4_comm N y, hkeq]
    field_simp
    ring
  rw [hpp, hst]
  have h2 : (1 + k) / (1 - k) + 1 = 2 / (1 - k) := by field_simp; ring
  rw [h2]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

private theorem gl_stereo_injective {N y₁ y₂ : R4} (hN : dot4 N N = 1) (hy₁ : dot4 y₁ y₁ = 1)
    (hy₂ : dot4 y₂ y₂ = 1) (hk₁ : dot4 y₁ N ≠ 1) (hk₂ : dot4 y₂ N ≠ 1)
    (h : stereographicFrom N y₁ = stereographicFrom N y₂) : y₁ = y₂ := by
  rw [gl_stereo_inv hN hy₁ hk₁, gl_stereo_inv hN hy₂ hk₂, h]

private theorem tw_one_sub_dot_ne {N y : R4} (hN : euclidNorm N = 1) (hy : euclidNorm y = 1) (hyN : y ≠ N) :
    1 - dot4 y N ≠ 0 := fun h0 =>
  hyN (gl_eq_of_dot4_eq_one (gl_dot4_self_of_unit hy) (gl_dot4_self_of_unit hN) (by linarith))

private theorem tw_stereo_ne {N y₁ y₂ : R4} (hN : euclidNorm N = 1) (hy₁ : euclidNorm y₁ = 1)
    (hy₂ : euclidNorm y₂ = 1) (h₁ : y₁ ≠ N) (h₂ : y₂ ≠ N) (hne : y₁ ≠ y₂) :
    stereographicFrom N y₁ ≠ stereographicFrom N y₂ := fun h =>
  hne (gl_stereo_injective (gl_dot4_self_of_unit hN) (gl_dot4_self_of_unit hy₁)
    (gl_dot4_self_of_unit hy₂) (fun e => (tw_one_sub_dot_ne hN hy₁ h₁) (by rw [e]; ring))
    (fun e => (tw_one_sub_dot_ne hN hy₂ h₂) (by rw [e]; ring)) h)

private theorem gl_euclidNorm_smul (c : ℝ) (v : R4) : euclidNorm (c • v) = |c| * euclidNorm v := by
  have h : dot4 (c • v) (c • v) = c ^ 2 * dot4 v v := by
    rw [gl_dot4_smul_left, gl_dot4_smul_right]; ring
  rw [euclidNorm, euclidNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem gl_euclidNorm_normalize {v : R4} (hv : v ≠ 0) : euclidNorm (radialNormalize v) = 1 := by
  have hp := gl_euclidNorm_pos hv
  rw [radialNormalize, gl_euclidNorm_smul, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']

private theorem gl_eq_smul_of_normalize {v y : R4} (hv : v ≠ 0) (h : radialNormalize v = y) :
    v = euclidNorm v • y := by
  rw [← h, radialNormalize, smul_smul, mul_inv_cancel₀ (gl_euclidNorm_pos hv).ne', one_smul]

private theorem sf_contDiff_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E → R4} (hy : ContDiff ℝ 2 y) (hne : ∀ p, y p ≠ 0) :
    ContDiff ℝ 2 fun p => radialNormalize (y p) := by
  have hd : ContDiff ℝ 2 fun p => dot4 (y p) (y p) := gl_contDiff_dot4 hy hy
  have hs : ContDiff ℝ 2 fun p => euclidNorm (y p) :=
    hd.sqrt fun p => (gl_dot4_self_pos (hne p)).ne'
  exact (hs.inv fun p => (gl_euclidNorm_pos (hne p)).ne').smul hy

end HryniewiczCriterion

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

private theorem lk_contDiffOn_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E → R4} {U : Set E} (hy : ContDiffOn ℝ 2 y U) (hne : ∀ p ∈ U, y p ≠ 0) :
    ContDiffOn ℝ 2 (fun p => radialNormalize (y p)) U := by
  have hd0 : ContDiff ℝ 2 fun x : R4 => dot4 x x := gl_contDiff_dot4 contDiff_id contDiff_id
  have hd : ContDiffOn ℝ 2 (fun p => dot4 (y p) (y p)) U := hd0.comp_contDiffOn hy
  have hs : ContDiffOn ℝ 2 (fun p => euclidNorm (y p)) U :=
    hd.sqrt fun p hp => (gl_dot4_self_pos (hne p hp)).ne'
  exact (hs.inv fun p hp => (gl_euclidNorm_pos (hne p hp)).ne').smul hy

private theorem lk_circle (s : ℝ) : circlePoint s ∈ closedUnitDisk := by
  simp [circlePoint, closedUnitDisk]

private theorem exists_pos_isLinkingNumber_zero_of_disk_near_aux (β γ : ℝ → R4)
    (hβ : ContDiff ℝ 2 β) (hγ : ContDiff ℝ 2 γ) (hβper : ∀ s, β (s + 1) = β s) (hγper : ∀ t, γ (t + 1) = γ t)
    (hβ0 : ∀ s, β s ≠ 0) (hγunit : ∀ t, euclidNorm (γ t) = 1) (hne : ∀ s t, radialNormalize (β s) ≠ γ t) :
    ∃ δ > 0, ∀ E : Plane → R4, ContDiff ℝ 2 E →
      (∀ v ∈ closedUnitDisk, E v ≠ 0 ∧ ∀ t, radialNormalize (E v) ≠ γ t) →
      (∀ s, ‖E (circlePoint s) - β s‖ ≤ δ) →
      IsLinkingNumber (fun s => radialNormalize (β s)) γ 0 := by
  classical
  -- the open set of admissible values
  set G : Set R4 := γ '' Icc 0 1 with hG
  have hGc : IsClosed G := (isCompact_Icc.image hγ.continuous).isClosed
  have hGm : ∀ t, γ t ∈ G := fun t => by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have hp : Function.Periodic γ 1 := hγper
    have h1 := hp.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h1
  set O : Set R4 := {y | y ≠ 0} ∩ radialNormalize ⁻¹' Gᶜ with hO
  have hnc : ContDiffOn ℝ 2 (fun y : R4 => radialNormalize y) {y | y ≠ 0} :=
    lk_contDiffOn_normalize contDiffOn_id fun p hp => hp
  have hOo : IsOpen O := hnc.continuousOn.isOpen_inter_preimage isOpen_ne hGc.isOpen_compl
  set K : Set R4 := β '' Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image hβ.continuous
  have hKm : ∀ t, β t ∈ K := fun t => by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have hp : Function.Periodic β 1 := hβper
    have h1 := hp.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h1
  have hKO : K ⊆ O := by
    rintro _ ⟨s, -, rfl⟩
    refine ⟨hβ0 s, ?_⟩
    rintro ⟨t, -, ht⟩
    exact hne s t ht.symm
  obtain ⟨δ, hδ, hthick⟩ := hKc.exists_cthickening_subset_open hOo hKO
  refine ⟨δ, hδ, fun E hE hEm hcl => ?_⟩
  have hcp : ContDiff ℝ 2 circlePoint := by
    unfold circlePoint
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hcper : ∀ s, circlePoint (s + 1) = circlePoint s := fun s => by
    simp only [circlePoint, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  -- the homotopy
  set χ : ℝ → ℝ := Real.smoothTransition with hχ
  have hχs : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff
  set Y : ℝ → ℝ → R4 := fun τ s => β s + (1 - χ τ) • (E (circlePoint s) - β s) with hY
  have hYs : ContDiff ℝ 2 (Function.uncurry Y) := by
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => β p.2 := hβ.comp contDiff_snd
    have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => E (circlePoint p.2) := hE.comp (hcp.comp contDiff_snd)
    have h3 : ContDiff ℝ 2 fun p : ℝ × ℝ => χ p.1 := hχs.comp contDiff_fst
    exact h1.add ((contDiff_const.sub h3).smul (h2.sub h1))
  have hYO : ∀ τ s, Y τ s ∈ O := fun τ s => by
    refine hthick (Metric.mem_cthickening_of_dist_le _ (β s) _ _ (hKm s) ?_)
    rw [dist_eq_norm, hY]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 := Real.smoothTransition.nonneg τ
    have h2 := Real.smoothTransition.le_one τ
    rw [abs_of_nonneg (by linarith)]
    calc (1 - χ τ) * ‖E (circlePoint s) - β s‖ ≤ 1 * δ :=
          mul_le_mul (by linarith) (hcl s) (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  set F : ℝ → ℝ → R4 := fun τ s => radialNormalize (Y τ s) with hF
  have hFs : ContDiff ℝ 2 (Function.uncurry F) := sf_contDiff_normalize hYs fun p => (hYO p.1 p.2).1
  have hFper : ∀ τ s, F τ (s + 1) = F τ s := fun τ s => by simp only [hF, hY, hβper, hcper]
  have hFu : ∀ τ s, euclidNorm (F τ s) = 1 := fun τ s => gl_euclidNorm_normalize (hYO τ s).1
  have hFne : ∀ τ s t, F τ s ≠ γ t := fun τ s t h => (hYO τ s).2 (by
    show radialNormalize (Y τ s) ∈ G
    rw [show radialNormalize (Y τ s) = γ t from h]; exact hGm t)
  have hF1 : F 1 = fun s => radialNormalize (β s) := by
    funext s; simp [hF, hY, hχ]
  have hF0 : F 0 = fun s => radialNormalize (E (circlePoint s)) := by
    funext s; simp [hF, hY, hχ]
  -- the disk
  set U : Set Plane := {v | E v ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne.preimage hE.continuous
  have hEU : ContDiffOn ℝ 2 (fun v => radialNormalize (E v)) U := lk_contDiffOn_normalize hE.contDiffOn fun p hp => hp
  have hDU : closedUnitDisk ⊆ U := fun v hv => (hEm v hv).1
  obtain ⟨N, hN, h1, h2⟩ := exists_unit_pole_off_surface_and_loop (fun v => radialNormalize (E v)) U
    (hEU.differentiableOn (by norm_num)) γ (hγ.differentiable (by norm_num))
  have hEu : ∀ v ∈ closedUnitDisk, euclidNorm (radialNormalize (E v)) = 1 := fun v hv =>
    gl_euclidNorm_normalize (hEm v hv).1
  have hNE : ∀ v ∈ closedUnitDisk, radialNormalize (E v) ≠ N := fun v hv => h1 v (hDU hv) (hEu v hv)
  have hγN : ∀ t, γ t ≠ N := fun t => h2 t (hγunit t)
  obtain ⟨ρ₀, hρ₀, hρ⟩ := gaussLinkingIntegral_disk_eq_sum_small_loops (fun v => radialNormalize (E v)) U hUo hDU hEU hEu
    γ hγ hγper hγunit ∅ (by simp) (fun v hv _ t => (hEm v hv).2 t) N hN hγN hNE
  have h3 := hρ (ρ₀ / 2) (half_pos hρ₀) (half_lt_self hρ₀)
  rw [Finset.sum_empty] at h3
  have h4 : IsLinkingNumber (F 0) γ 0 := by
    refine isLinkingNumber_of_gaussLinkingIntegral_eq (F 0) γ (hFs.comp (contDiff_const.prodMk contDiff_id)) hγ (hFper 0)
      hγper (hFu 0) hγunit (hFne 0) N hN (fun s => ⟨?_, hγN s⟩) 0 ?_
    · rw [hF0]; exact hNE _ (lk_circle s)
    · rw [hF0, h3]; simp
  rw [← hF1]
  exact isLinkingNumber_of_homotopy F γ hFs hγ hFper hγper hFu hγunit hFne 0 h4

end HryniewiczCriterion

open HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

private theorem solution (β γ : ℝ → R4)
    (hβ : ContDiff ℝ 2 β) (hγ : ContDiff ℝ 2 γ) (hβper : ∀ s, β (s + 1) = β s) (hγper : ∀ t, γ (t + 1) = γ t)
    (hβ0 : ∀ s, β s ≠ 0) (hγunit : ∀ t, euclidNorm (γ t) = 1) (hne : ∀ s t, radialNormalize (β s) ≠ γ t) :
    ∃ δ > 0, ∀ E : Plane → R4, ContDiff ℝ 2 E →
      (∀ v ∈ closedUnitDisk, E v ≠ 0 ∧ ∀ t, radialNormalize (E v) ≠ γ t) →
      (∀ s, ‖E (circlePoint s) - β s‖ ≤ δ) →
      IsLinkingNumber (fun s => radialNormalize (β s)) γ 0 :=
  exists_pos_isLinkingNumber_zero_of_disk_near_aux β γ hβ hγ hβper hγper hβ0 hγunit hne

end

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

/-- Loops close to the boundary of a disk in the complement of a loop. Let `β` be a `C²` loop in `ℝ⁴ \ {0}` whose radial projection
to `S³` misses the `C²` loop `γ`. There is `δ > 0` such that `β / |β|` and `γ` have linking number `0` as soon as some `C²` disk in
`ℝ⁴ \ {0}`, whose radial projection misses `γ`, has boundary loop `δ`-close to `β`. -/
theorem exists_pos_isLinkingNumber_zero_of_disk_near (β γ : ℝ → R4)
    (hβ : ContDiff ℝ 2 β) (hγ : ContDiff ℝ 2 γ) (hβper : ∀ s, β (s + 1) = β s) (hγper : ∀ t, γ (t + 1) = γ t)
    (hβ0 : ∀ s, β s ≠ 0) (hγunit : ∀ t, euclidNorm (γ t) = 1) (hne : ∀ s t, radialNormalize (β s) ≠ γ t) :
    ∃ δ > 0, ∀ E : Plane → R4, ContDiff ℝ 2 E →
      (∀ v ∈ closedUnitDisk, E v ≠ 0 ∧ ∀ t, radialNormalize (E v) ≠ γ t) →
      (∀ s, ‖E (circlePoint s) - β s‖ ≤ δ) →
      IsLinkingNumber (fun s => radialNormalize (β s)) γ 0 := by
  first
  | exact _root_.solution β γ hβ hγ hβper hγper hβ0 hγunit hne
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
