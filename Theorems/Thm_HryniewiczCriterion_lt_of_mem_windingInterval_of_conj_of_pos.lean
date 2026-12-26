import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Theorems.Thm_FiniteEnergyPlane_lt_of_mem_windingInterval_of_conj_of_loop

section




namespace HryniewiczCriterion

private theorem exists_eq_smul_rotationVector (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ r β : ℝ, 0 < r ∧ v = r • rotationVector β := by
  refine ⟨‖(⟨v 0, v 1⟩ : ℂ)‖, Complex.arg ⟨v 0, v 1⟩, ?_, ?_⟩
  · rw [norm_pos_iff]
    intro h
    apply hv
    ext i; fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  · ext i; fin_cases i
    · simpa [rotationVector] using (Complex.norm_mul_cos_arg (⟨v 0, v 1⟩ : ℂ)).symm
    · simpa [rotationVector] using (Complex.norm_mul_sin_arg (⟨v 0, v 1⟩ : ℂ)).symm

private theorem lt_of_mem_windingInterval_of_conj_of_pos_aux (φ M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (hMc : ContinuousOn M (Set.Icc 0 1)) (hM1 : M 1 = M 0)
    (hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (M t).det)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ β : ℝ,
      0 < dotProduct (rotationVector (c + β)) ((M t).mulVec (rotationVector β))) (k : ℤ)
    (h : ∀ d ∈ windingInterval (fun t => M t * φ t * (M 0)⁻¹), (k : ℝ) < d) :
    ∀ d ∈ windingInterval φ, (k : ℝ) < d := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set σ : ℝ → ℝ := fun t => (Real.sqrt (M t).det)⁻¹ with hσ
  have hσp : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < σ t := fun t ht =>
    inv_pos.2 (Real.sqrt_pos.2 (hdet t ht))
  set G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => σ t • M t with hG
  have hdc : ContinuousOn (fun t => (M t).det) (Set.Icc 0 1) :=
    (Continuous.matrix_det continuous_id).comp_continuousOn hMc
  have hσc : ContinuousOn σ (Set.Icc 0 1) :=
    (Real.continuous_sqrt.comp_continuousOn hdc).inv₀ fun t ht =>
      (Real.sqrt_pos.2 (hdet t ht)).ne'
  have hGc : ContinuousOn G (Set.Icc 0 1) := hσc.smul hMc
  have hGd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (G t).det = 1 := by
    intro t ht
    have h1 := Real.sq_sqrt (hdet t ht).le
    have h2 := (Real.sqrt_pos.2 (hdet t ht)).ne'
    simp only [hG, hσ, Matrix.det_smul, Fintype.card_fin]
    rw [inv_pow, h1, inv_mul_cancel₀ (hdet t ht).ne']
  have hG1 : G 1 = G 0 := by simp only [hG, hσ, hM1]
  have hG0u : IsUnit (G 0).det := by rw [hGd 0 h0]; exact isUnit_one
  have hM0u : IsUnit (M 0).det := (hdet 0 h0).ne'.isUnit
  -- the vector `G(0)⁻¹ e₁`
  set v₀ := ((G 0)⁻¹).mulVec (rotationVector 0) with hv₀
  have hv₀0 : v₀ ≠ 0 := by
    intro hz
    have : (G 0).mulVec v₀ = rotationVector 0 := by
      rw [hv₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG0u, Matrix.one_mulVec]
    rw [hz, Matrix.mulVec_zero] at this
    have := congrFun this 0
    simp [rotationVector] at this
  obtain ⟨r, β, hr, hvr⟩ := exists_eq_smul_rotationVector v₀ hv₀0
  let u : ℝ → Fin 2 → ℝ := fun t => (G t).mulVec v₀
  have huc : ContinuousOn u (Set.Icc 0 1) :=
    (Continuous.matrix_mulVec continuous_id continuous_const).comp_continuousOn hGc
  have hu0 : ContinuousOn (fun t => u t 0) (Set.Icc 0 1) :=
    (continuous_apply 0).comp_continuousOn huc
  have hu1 : ContinuousOn (fun t => u t 1) (Set.Icc 0 1) :=
    (continuous_apply 1).comp_continuousOn huc
  let A : ℝ → ℝ := fun t => Real.cos (c + β) * u t 0 + Real.sin (c + β) * u t 1
  let B : ℝ → ℝ := fun t => -Real.sin (c + β) * u t 0 + Real.cos (c + β) * u t 1
  have hAp : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < A t := by
    intro t ht
    have h1 := mul_pos (mul_pos (hσp t ht) hr) (hpos t ht β)
    have h2 : A t = σ t * r * dotProduct (rotationVector (c + β))
        ((M t).mulVec (rotationVector β)) := by
      simp only [A, u, hG, hvr, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct, Fin.sum_univ_two, rotationVector,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h2]; exact h1
  have hAc : ContinuousOn A (Set.Icc 0 1) :=
    (continuousOn_const.mul hu0).add (continuousOn_const.mul hu1)
  have hBc : ContinuousOn B (Set.Icc 0 1) :=
    (continuousOn_const.mul hu0).add (continuousOn_const.mul hu1)
  let θ : ℝ → ℝ := fun t => c + β + Real.arctan (B t / A t)
  have hθc : ContinuousOn θ (Set.Icc 0 1) :=
    continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
      (hBc.div hAc fun t ht => (hAp t ht).ne'))
  have hu01 : u 1 = u 0 := by simp only [u, hG1]
  have hθ1 : θ 1 = θ 0 := by simp only [θ, A, B, hu01]
  refine FiniteEnergyPlane.lt_of_mem_windingInterval_of_conj_of_loop φ G hGc hGd hG1 θ hθc hθ1
    ?_ k ?_
  · intro t ht
    have hs : 0 < Real.sqrt (1 + (B t / A t) ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨A t * Real.sqrt (1 + (B t / A t) ^ 2), mul_pos (hAp t ht) hs, ?_⟩
    have hu : (G t * (G 0)⁻¹).mulVec (rotationVector 0) = u t := by
      simp only [u, hv₀, Matrix.mulVec_mulVec]
    rw [hu]
    have hcs := Real.sin_sq_add_cos_sq (c + β)
    have hA := (hAp t ht).ne'
    have e0 : u t 0 = Real.cos (c + β) * A t - Real.sin (c + β) * B t := by
      simp only [A, B]; linear_combination (-u t 0) * hcs
    have e1 : u t 1 = Real.sin (c + β) * A t + Real.cos (c + β) * B t := by
      simp only [A, B]; linear_combination (-u t 1) * hcs
    have hc' : A t * Real.sqrt (1 + (B t / A t) ^ 2) * Real.cos (Real.arctan (B t / A t)) = A t := by
      rw [Real.cos_arctan]; field_simp
    have hs' : A t * Real.sqrt (1 + (B t / A t) ^ 2) * Real.sin (Real.arctan (B t / A t)) = B t := by
      rw [Real.sin_arctan]; field_simp
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, rotationVector, Matrix.cons_val_zero, θ,
        Real.cos_add (c + β)]
      rw [e0]
      linear_combination (-Real.cos (c + β)) * hc' + Real.sin (c + β) * hs'
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, rotationVector, Matrix.cons_val_one, θ,
        Real.sin_add (c + β), Matrix.cons_val_fin_one]
      rw [e1]
      linear_combination (-Real.sin (c + β)) * hc' - Real.cos (c + β) * hs'
  · rintro d ⟨s, hs, η, ⟨hηc, hη0, hη⟩, rfl⟩
    refine h _ ⟨s, hs, η, ⟨hηc, hη0, fun t ht => ?_⟩, rfl⟩
    obtain ⟨ρ, hρ, he⟩ := hη t ht
    have hrel : G t * φ t * (G 0)⁻¹ = (σ t * (σ 0)⁻¹) • (M t * φ t * (M 0)⁻¹) := by
      have : (G 0)⁻¹ = (σ 0)⁻¹ • (M 0)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        simp only [hG]
        rw [smul_mul_smul_comm, mul_inv_cancel₀ (hσp 0 h0).ne', one_smul,
          Matrix.mul_nonsing_inv _ hM0u]
      rw [this]
      simp only [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm]
    have hq : 0 < σ t * (σ 0)⁻¹ := mul_pos (hσp t ht) (inv_pos.2 (hσp 0 h0))
    refine ⟨(σ t * (σ 0)⁻¹)⁻¹ * ρ, mul_pos (inv_pos.2 hq) hρ, ?_⟩
    simp only [hrel, Matrix.smul_mulVec] at he
    rw [mul_smul, ← he, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (φ M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (hMc : ContinuousOn M (Set.Icc 0 1)) (hM1 : M 1 = M 0)
    (hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (M t).det)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ β : ℝ,
      0 < dotProduct (rotationVector (c + β)) ((M t).mulVec (rotationVector β))) (k : ℤ)
    (h : ∀ d ∈ windingInterval (fun t => M t * φ t * (M 0)⁻¹), (k : ℝ) < d) :
    ∀ d ∈ windingInterval φ, (k : ℝ) < d :=
  lt_of_mem_windingInterval_of_conj_of_pos_aux φ M c hMc hM1 hdet hpos k h

end

namespace HryniewiczCriterion

/-- Let `M` be a loop of `2 × 2` matrices with positive determinant, all of which turn every vector by
an angle within `π / 2` of a fixed angle `c`, and let `φ` be any path. If every element of the winding
interval of `t ↦ M(t) φ(t) M(0)⁻¹` is greater than the integer `k`, then so is every element of the
winding interval of `φ`. -/
theorem lt_of_mem_windingInterval_of_conj_of_pos (φ M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (hMc : ContinuousOn M (Set.Icc 0 1)) (hM1 : M 1 = M 0)
    (hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (M t).det)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ β : ℝ,
      0 < dotProduct (rotationVector (c + β)) ((M t).mulVec (rotationVector β))) (k : ℤ)
    (h : ∀ d ∈ windingInterval (fun t => M t * φ t * (M 0)⁻¹), (k : ℝ) < d) :
    ∀ d ∈ windingInterval φ, (k : ℝ) < d := by
  first
  | exact _root_.solution φ M c hMc hM1 hdet hpos k h
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
