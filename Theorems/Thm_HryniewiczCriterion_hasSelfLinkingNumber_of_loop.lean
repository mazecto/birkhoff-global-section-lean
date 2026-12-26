import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_SmoothLoop_exists_contDiff_reparametrization_of_range_eq
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_pushOff_of_isotopy
import Theorems.Thm_HryniewiczCriterion_linearIndependent_of_liouvilleForm_pos
import Theorems.Thm_HryniewiczCriterion_exists_hamiltonianFlow
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_hopf_pushOff
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_pushOff_reparam
import Theorems.Thm_HryniewiczCriterion_contDiff_of_isTrajectory

section




namespace HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace T116SL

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

private theorem fderiv_eq (H : R4 → ℝ) (y v : R4) :
    fderiv ℝ H y v = v 0 * partialDeriv H y 0 + v 1 * partialDeriv H y 1 + v 2 * partialDeriv H y 2
      + v 3 * partialDeriv H y 3 := by
  have h : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1
      + v 3 • (Pi.single 3 1 : R4) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul, partialDeriv]

end T116SL

open T116SL

private theorem hasSelfLinkingNumber_of_loop_aux (m : ℤ) (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (γ : ℝ → R4)
    (hγ : ContDiff ℝ ∞ γ) (hper : ∀ s, γ (s + 1) = γ s)
    (hinj : ∀ s t μ : ℝ, 0 < μ → γ s = μ • γ t → ∃ n : ℤ, s = t + n)
    (hpos : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) m)
    (h1 : range (fun s => radialNormalize (γ s)) = radialNormalize '' P.image) :
    HasSelfLinkingNumber H P m := by
  -- the orbit
  set y : ℝ → R4 := fun s => P.x (P.T * s) with hy
  have hT := P.T_pos
  have hxs := contDiff_of_isTrajectory hS.1 P.trajectory
  have hys : ContDiff ℝ ∞ y := hxs.comp (contDiff_const.mul contDiff_id)
  have hyp : ∀ s, y (s + 1) = y s := fun s => by
    simp only [hy, mul_add, mul_one, P.periodic]
  have hylev : ∀ s, H (y s) = 1 := fun s => P.trajectory.2 _
  have hyr : ∀ s, 0 < fderiv ℝ H (y s) (y s) := fun s => hS.2.2 _ (hylev s)
  have hy0 : ∀ s, y s ≠ 0 := fun s h => by have := hyr s; rw [h] at this; simp at this
  have hyd : ∀ s, HasDerivAt y (P.T • hamiltonianVectorField H (y s)) s := fun s => by
    have h2 : HasDerivAt (fun s : ℝ => P.T * s) P.T s := by
      simpa using (hasDerivAt_id s).const_mul P.T
    exact (P.trajectory.1 (P.T * s)).scomp s h2
  have hyl : ∀ s, 0 < liouvilleForm (y s) (deriv y s) := by
    intro s
    have h2 : liouvilleForm (y s) (P.T • hamiltonianVectorField H (y s)) =
        P.T * (fderiv ℝ H (y s) (y s) / 2) := by
      rw [fderiv_eq]; simp [liouvilleForm, hamiltonianVectorField]; ring
    rw [(hyd s).deriv, h2]
    exact mul_pos hT (half_pos (hyr s))
  have hyi : ∀ s t μ : ℝ, 0 < μ → y s = μ • y t → ∃ n : ℤ, s = t + n := by
    intro s t μ hμ he
    have hμ1 : μ = 1 := (hS.2.1 _ (hy0 t)).unique ⟨hμ, by rw [← he]; exact hylev s⟩
      ⟨one_pos, by rw [one_smul]; exact hylev t⟩
    rw [hμ1, one_smul] at he
    -- the flow makes the difference of times a period
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) ≤ s - t ∧ s - t < n + 1 :=
      ⟨⌊s - t⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
    refine ⟨n, ?_⟩
    by_contra hne
    obtain ⟨Φ, -, -, hΦ⟩ := exists_hamiltonianFlow H hS
    have hfl := (hΦ P.x P.trajectory).1
    have e1 : P.x (P.T * (s - t)) = P.x 0 := by
      have h2 := hfl (-(P.T * t)) (P.T * s)
      have h3 := hfl (-(P.T * t)) (P.T * t)
      have he' : P.x (P.T * s) = P.x (P.T * t) := he
      rw [he', h3] at h2
      rw [add_neg_cancel] at h2
      rw [h2]; congr 1; ring
    have hpT : Function.Periodic P.x P.T := P.periodic
    have e2 : P.x (P.T * (s - t) - n * P.T) = P.x 0 := by
      rw [hpT.sub_int_mul_eq n, e1]
    refine hP (P.T * (s - t) - n * P.T) ?_ ?_ e2
    · have : (n : ℝ) < s - t := lt_of_le_of_ne hn.1 fun h => hne (by linarith)
      nlinarith
    · nlinarith [hn.2]
  -- normalizing a positively transverse loop
  have hnorm : ∀ γ : ℝ → R4, ContDiff ℝ ∞ γ → (∀ s, 0 < liouvilleForm (γ s) (deriv γ s)) →
      ContDiff ℝ ∞ (fun s => radialNormalize (γ s)) ∧
      ∀ s, 0 < liouvilleForm (radialNormalize (γ s)) (deriv (fun s => radialNormalize (γ s)) s) := by
    intro γ hγ hl
    have h0 : ∀ s, γ s ≠ 0 := fun s => ne_zero_of_liou (hl s)
    have hn := (nrm_contDiff hγ h0).inv fun s => (nrm_pos (h0 s)).ne'
    refine ⟨hn.smul hγ, fun s => ?_⟩
    have hD := ((hn.differentiable (by simp) s).hasDerivAt).smul
      ((hγ.differentiable (by simp) s).hasDerivAt)
    have hD' : deriv (fun s => radialNormalize (γ s)) s = _ := hD.deriv
    rw [hD', add_comm, radialNormalize, liou_calc]
    exact mul_pos (mul_pos (inv_pos.2 (nrm_pos (h0 s))) (inv_pos.2 (nrm_pos (h0 s)))) (hl s)
  have hray : ∀ a b : R4, a ≠ 0 → b ≠ 0 → radialNormalize a = radialNormalize b →
      ∃ μ : ℝ, 0 < μ ∧ a = μ • b := by
    intro a b ha hb h
    refine ⟨euclidNorm a * (euclidNorm b)⁻¹, mul_pos (nrm_pos ha) (inv_pos.2 (nrm_pos hb)), ?_⟩
    rw [mul_smul, show (euclidNorm b)⁻¹ • b = radialNormalize b from rfl, ← h]
    exact eq_smul_radialNormalize ha
  have hγ1 := hγ
  have hγl := hpos
  have hγ0 : ∀ s, γ s ≠ 0 := fun s => ne_zero_of_liou (hγl s)
  obtain ⟨hαs, hαl⟩ := hnorm γ hγ1 hγl
  obtain ⟨hβs, hβl⟩ := hnorm y hys hyl
  have hz : ∀ v : R4, liouvilleForm v 0 = 0 := fun v => by simp [liouvilleForm]
  have hyran : radialNormalize '' P.image = range fun s => radialNormalize (y s) := by
    ext v; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t / P.T, ?_⟩
      simp only [hy]; rw [mul_div_cancel₀ _ hT.ne']
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨P.T * s, rfl⟩, rfl⟩
  obtain ⟨h, ε, hε, hhs, hhp, hhd, hβα⟩ := SmoothLoop.exists_contDiff_reparametrization_of_range_eq
    (fun s => radialNormalize (γ s)) (fun s => radialNormalize (y s)) hαs hβs
    (fun s => by simp only [hper]) (fun s => by simp only [hyp])
    (fun s t he => by
      obtain ⟨μ, hμ, he⟩ := hray _ _ (hγ0 s) (hγ0 t) he
      exact hinj s t μ hμ he)
    (fun s t he => by
      obtain ⟨μ, hμ, he⟩ := hray _ _ (hy0 s) (hy0 t) he
      exact hyi s t μ hμ he)
    (fun s hd => by have := hαl s; rw [hd, hz] at this; exact lt_irrefl _ this)
    (fun s hd => by have := hβl s; rw [hd, hz] at this; exact lt_irrefl _ this)
    (by rw [h1, hyran])
  have hhD : ∀ s, HasDerivAt h (deriv h s) s := fun s =>
    (hhs.differentiable (by simp) s).hasDerivAt
  have hh0 : ∀ s, 0 < deriv h s := by
    intro s
    have hD := ((hαs.differentiable (by simp) (h s)).hasDerivAt).scomp s (hhD s)
    have hfe : (fun s => radialNormalize (y s)) = (fun s => radialNormalize (γ s)) ∘ h :=
      funext hβα
    have h2 := hβl s
    rw [hfe, hD.deriv, hβα s] at h2
    have h3 := liou_calc (radialNormalize (γ (h s)))
      (deriv (fun s => radialNormalize (γ s)) (h s)) 1 0 (deriv h s)
    rw [one_smul, zero_smul, zero_add, one_mul] at h3
    rw [h3] at h2
    exact (pos_iff_pos_of_mul_pos h2).2 (hαl (h s))
  have hε1 : ε = 1 := by
    rcases hε with h2 | h2
    · exact h2
    · have h3 := strictMono_of_deriv_pos hh0 (zero_lt_one (α := ℝ))
      have h4 := hhp 0
      rw [zero_add, h2] at h4
      push_cast at h4
      linarith
  rw [hε1, Int.cast_one] at hhp
  -- scale and framing
  have hn1 := nrm_contDiff hys hy0
  have hn2 := nrm_contDiff (hγ1.comp hhs) (fun s => hγ0 (h s))
  have hni := hn1.inv fun s => (nrm_pos (hy0 s)).ne'
  have hfd : ContDiff ℝ ∞ (fun s => fderiv ℝ H (y s)) :=
    (hS.1.fderiv_right (m := ∞) (by simp)).comp hys
  have hq := (hfd.clm_apply (Q2_contDiff.comp hys)).div (hfd.clm_apply hys) fun s => (hyr s).ne'
  have hfin := isLinkingNumber_pushOff_reparam m γ hγ1 hper hinj hγl h
    (fun s => euclidNorm (y s) * (euclidNorm (γ (h s)))⁻¹)
    (fun s => (euclidNorm (y s))⁻¹)
    (fun s => -((euclidNorm (y s))⁻¹ * (fderiv ℝ H (y s) (quatQ2 (y s)) / fderiv ℝ H (y s) (y s))))
    hhs hhp hh0 (hn1.mul (hn2.inv fun s => (nrm_pos (hγ0 (h s))).ne')) hni (hni.mul hq).neg
    (fun s => by simp only [hyp, hhp, hper]) (fun s => by simp only [hyp])
    (fun s => by simp only [hyp])
    (fun s => mul_pos (nrm_pos (hy0 s)) (inv_pos.2 (nrm_pos (hγ0 (h s)))))
    (fun s => inv_pos.2 (nrm_pos (hy0 s))) hlink
  have hκ : ∀ s, (euclidNorm (y s) * (euclidNorm (γ (h s)))⁻¹) • γ (h s) = y s := by
    intro s
    rw [mul_smul, show (euclidNorm (γ (h s)))⁻¹ • γ (h s) = radialNormalize (γ (h s)) from rfl]
    have := hβα s
    rw [← this]; exact (eq_smul_radialNormalize (hy0 s)).symm
  simp only [hκ] at hfin
  obtain ⟨ε₀, h2, h3⟩ := hfin
  refine ⟨ε₀, h2, fun ε h4 h5 => ?_⟩
  have h6 := h3 ε h4 h5
  have e : pushOffLoop H P ε = fun s => radialNormalize (y s + ε • ((euclidNorm (y s))⁻¹ •
      quatQ2 (y s) + -((euclidNorm (y s))⁻¹ *
        (fderiv ℝ H (y s) (quatQ2 (y s)) / fderiv ℝ H (y s) (y s))) • y s)) := by
    ext1 s
    show radialNormalize (y s + ε • xiFrame1 H (y s)) = _
    rw [xiFrame1, xiFrameRaw, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  rw [e]; exact h6

end

end HryniewiczCriterion

open HryniewiczCriterion

open Set
open scoped ContDiff

private theorem solution (m : ℤ) (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (γ : ℝ → R4)
    (hγ : ContDiff ℝ ∞ γ) (hper : ∀ s, γ (s + 1) = γ s)
    (hinj : ∀ s t μ : ℝ, 0 < μ → γ s = μ • γ t → ∃ n : ℤ, s = t + n)
    (hpos : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) m)
    (h1 : range (fun s => radialNormalize (γ s)) = radialNormalize '' P.image) :
    HasSelfLinkingNumber H P m :=
  hasSelfLinkingNumber_of_loop_aux m H hS P hP γ hγ hper hinj hpos hlink h1

end

namespace HryniewiczCriterion

open Set
open scoped ContDiff

/-- The self-linking number of a prime periodic orbit on a strictly star-shaped level can be computed from
any positively transverse loop with the same radial projection. Let `γ` be a smooth `1`-periodic loop in
`ℝ⁴ \ {0}`, embedded after radial projection and positively transverse to `ker λ₀`, whose radial projection
has the same image as that of `P`. If `γ` has linking number `m` with its small push-offs along `Q₂ γ`, then
`P` has self-linking number `m`. -/
theorem hasSelfLinkingNumber_of_loop (m : ℤ) (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (γ : ℝ → R4)
    (hγ : ContDiff ℝ ∞ γ) (hper : ∀ s, γ (s + 1) = γ s)
    (hinj : ∀ s t μ : ℝ, 0 < μ → γ s = μ • γ t → ∃ n : ℤ, s = t + n)
    (hpos : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) m)
    (h1 : range (fun s => radialNormalize (γ s)) = radialNormalize '' P.image) :
    HasSelfLinkingNumber H P m := by
  first
  | exact _root_.solution m H hS P hP γ hγ hper hinj hpos hlink h1
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
