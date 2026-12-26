import Definitions.Def_BirkhoffGlobalSection
import Mathlib.Order.Monotone.Defs
import Definitions.Def_BirkhoffShootingArcs
import Theorems.Thm_BirkhoffGlobalSection_birkhoff_near_quadrant_monotone
import Theorems.Thm_BirkhoffGlobalSection_birkhoff_near_arc_continuity
import Theorems.Thm_BirkhoffGlobalSection_birkhoff_near_arc_small
import Theorems.Thm_BirkhoffGlobalSection_birkhoff_near_arc_end_weak
import Theorems.Thm_BirkhoffGlobalSection_birkhoff_far_arc_continuity
import Theorems.Thm_BirkhoffGlobalSection_birkhoff_far_arc_small
import Theorems.Thm_BirkhoffGlobalSection_birkhoff_far_arc_end_rest
import Theorems.Thm_BirkhoffGlobalSection_left_component_position_radius_lt_one
import Theorems.Thm_BirkhoffGlobalSection_leftCollisionPoint_mem_leftEnergyComponent
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos
import Theorems.Thm_BirkhoffGlobalSection_partial_derivative_eq_update_deriv
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_flow_antipodally_equivariant
import Theorems.Thm_PlanarTopology_interlaced_arcs_in_rectangle
import Mathlib

section




namespace BirkhoffGlobalSection

namespace T116H

open Set Filter Topology Function

private lemma K_differentiableAt (μ c : ℝ) (s : Phase) (hD : 0 < secondCollisionDistanceSq s) :
    DifferentiableAt ℝ (leviCivitaHamiltonian μ c) s := by
  have hN : Real.sqrt (secondCollisionDistanceSq s) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  unfold leviCivitaHamiltonian wNormSq zNormSq
  have hsq : DifferentiableAt ℝ (fun s : Phase => Real.sqrt (secondCollisionDistanceSq s)) s := by
    unfold secondCollisionDistanceSq at hD ⊢
    exact (by fun_prop : DifferentiableAt ℝ (fun s : Phase =>
      (2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2) s).sqrt hD.ne'
  fun_prop (disch := assumption)

private lemma K_line0 (μ c : ℝ) (s : Phase) (hD : 0 < secondCollisionDistanceSq s) :
    HasDerivAt (fun t : ℝ => leviCivitaHamiltonian μ c (Function.update s 0 t))
      (2 * c * s 0 + 4 * s 0 * (s 0 * s 3 - s 1 * s 2) + 2 * (s 0 ^ 2 + s 1 ^ 2) * s 3
        - μ * s 3 - μ * (2 * s 0 / Real.sqrt (secondCollisionDistanceSq s)
          - 4 * (s 0 ^ 2 + s 1 ^ 2) * s 0 * (2 * (s 0 ^ 2 + s 1 ^ 2) - 1) /
            Real.sqrt (secondCollisionDistanceSq s) ^ 3)) (s 0) := by
  have e : (fun t : ℝ => leviCivitaHamiltonian μ c (Function.update s 0 t)) =
      fun t => (s 2 ^ 2 + s 3 ^ 2) / 2 + c * (t ^ 2 + s 1 ^ 2) - (1 - μ) / 2
        + 2 * (t ^ 2 + s 1 ^ 2) * (t * s 3 - s 1 * s 2) - μ * (t * s 3 + s 1 * s 2)
        - μ * (t ^ 2 + s 1 ^ 2) / Real.sqrt ((2 * (t ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * t * s 1) ^ 2) := by
    funext t
    simp [leviCivitaHamiltonian, wNormSq, zNormSq, secondCollisionDistanceSq, Function.update]
  rw [e]
  have hx := hasDerivAt_id' (s 0)
  have hin : HasDerivAt (fun t : ℝ => (2 * (t ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * t * s 1) ^ 2)
      (8 * s 0 * (2 * (s 0 ^ 2 + s 1 ^ 2) - 1)) (s 0) := by
    have := ((((hx.fun_pow 2).sub_const (s 1 ^ 2)).const_mul 2).sub_const 1).fun_pow 2
      |>.fun_add (((hx.const_mul 4).mul_const (s 1)).fun_pow 2)
    refine this.congr_deriv ?_
    simp; ring
  have hD' : (2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2 ≠ 0 := hD.ne'
  have hS := hin.sqrt hD'
  have hNpos : 0 < Real.sqrt ((2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2) :=
    Real.sqrt_pos.2 hD
  have hsq := Real.sq_sqrt hD.le
  have hP := (hx.fun_pow 2).add_const (s 1 ^ 2)
  have htot := (((((hP.const_mul c).const_add ((s 2 ^ 2 + s 3 ^ 2) / 2)).sub_const ((1 - μ) / 2)).fun_add
    ((hP.const_mul 2).fun_mul ((hx.mul_const (s 3)).sub_const (s 1 * s 2)))).fun_sub
    ((hx.mul_const (s 3)).add_const (s 1 * s 2) |>.const_mul μ)).fun_sub
    ((hP.const_mul μ).fun_div hS hNpos.ne')
  refine htot.congr_deriv ?_
  unfold secondCollisionDistanceSq at hsq ⊢
  generalize Real.sqrt ((2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2) = N at *
  have hNne : N ≠ 0 := hNpos.ne'
  field_simp
  ring

private lemma K_line1 (μ c : ℝ) (s : Phase) (hD : 0 < secondCollisionDistanceSq s) :
    HasDerivAt (fun t : ℝ => leviCivitaHamiltonian μ c (Function.update s 1 t))
      (2 * c * s 1 + 4 * s 1 * (s 0 * s 3 - s 1 * s 2) - 2 * (s 0 ^ 2 + s 1 ^ 2) * s 2
        - μ * s 2 - μ * (2 * s 1 / Real.sqrt (secondCollisionDistanceSq s)
          - 4 * (s 0 ^ 2 + s 1 ^ 2) * s 1 * (2 * (s 0 ^ 2 + s 1 ^ 2) + 1) /
            Real.sqrt (secondCollisionDistanceSq s) ^ 3)) (s 1) := by
  have e : (fun t : ℝ => leviCivitaHamiltonian μ c (Function.update s 1 t)) =
      fun t => (s 2 ^ 2 + s 3 ^ 2) / 2 + c * (s 0 ^ 2 + t ^ 2) - (1 - μ) / 2
        + 2 * (s 0 ^ 2 + t ^ 2) * (s 0 * s 3 - t * s 2) - μ * (s 0 * s 3 + t * s 2)
        - μ * (s 0 ^ 2 + t ^ 2) / Real.sqrt ((2 * (s 0 ^ 2 - t ^ 2) - 1) ^ 2 + (4 * s 0 * t) ^ 2) := by
    funext t
    simp [leviCivitaHamiltonian, wNormSq, zNormSq, secondCollisionDistanceSq, Function.update]
  rw [e]
  have hx := hasDerivAt_id' (s 1)
  have hin : HasDerivAt (fun t : ℝ => (2 * (s 0 ^ 2 - t ^ 2) - 1) ^ 2 + (4 * s 0 * t) ^ 2)
      (8 * s 1 * (2 * (s 0 ^ 2 + s 1 ^ 2) + 1)) (s 1) := by
    have := ((((hx.fun_pow 2).const_sub (s 0 ^ 2)).const_mul 2).sub_const 1).fun_pow 2
      |>.fun_add ((hx.const_mul (4 * s 0)).fun_pow 2)
    refine this.congr_deriv ?_
    simp; ring
  have hD' : (2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2 ≠ 0 := hD.ne'
  have hS := hin.sqrt hD'
  have hNpos : 0 < Real.sqrt ((2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2) :=
    Real.sqrt_pos.2 hD
  have hsq := Real.sq_sqrt hD.le
  have hP := (hx.fun_pow 2).const_add (s 0 ^ 2)
  have htot := (((((hP.const_mul c).const_add ((s 2 ^ 2 + s 3 ^ 2) / 2)).sub_const ((1 - μ) / 2)).fun_add
    ((hP.const_mul 2).fun_mul ((hx.mul_const (s 2)).const_sub (s 0 * s 3)))).fun_sub
    ((hx.mul_const (s 2)).const_add (s 0 * s 3) |>.const_mul μ)).fun_sub
    ((hP.const_mul μ).fun_div hS hNpos.ne')
  refine htot.congr_deriv ?_
  unfold secondCollisionDistanceSq at hsq ⊢
  generalize Real.sqrt ((2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2) = N at *
  have hNne : N ≠ 0 := hNpos.ne'
  field_simp
  ring

private lemma K_line2 (μ c : ℝ) (s : Phase) :
    HasDerivAt (fun t : ℝ => leviCivitaHamiltonian μ c (Function.update s 2 t))
      (s 2 - 2 * (s 0 ^ 2 + s 1 ^ 2) * s 1 - μ * s 1) (s 2) := by
  have e : (fun t : ℝ => leviCivitaHamiltonian μ c (Function.update s 2 t)) =
      fun t => (t ^ 2 + s 3 ^ 2) / 2 + c * (s 0 ^ 2 + s 1 ^ 2) - (1 - μ) / 2
        + 2 * (s 0 ^ 2 + s 1 ^ 2) * (s 0 * s 3 - s 1 * t) - μ * (s 0 * s 3 + s 1 * t)
        - μ * (s 0 ^ 2 + s 1 ^ 2) / Real.sqrt (secondCollisionDistanceSq s) := by
    funext t
    simp [leviCivitaHamiltonian, wNormSq, zNormSq, secondCollisionDistanceSq, Function.update]
  rw [e]
  have hx := hasDerivAt_id' (s 2)
  have := ((((((hx.fun_pow 2).add_const (s 3 ^ 2)).div_const 2).add_const (c * (s 0 ^ 2 + s 1 ^ 2))).sub_const
    ((1 - μ) / 2)).fun_add (((hx.const_mul (s 1)).const_sub (s 0 * s 3)).const_mul
      (2 * (s 0 ^ 2 + s 1 ^ 2)))).fun_sub (((hx.const_mul (s 1)).const_add (s 0 * s 3)).const_mul μ)
    |>.sub_const (μ * (s 0 ^ 2 + s 1 ^ 2) / Real.sqrt (secondCollisionDistanceSq s))
  refine this.congr_deriv ?_
  simp; try ring

private lemma K_line3 (μ c : ℝ) (s : Phase) :
    HasDerivAt (fun t : ℝ => leviCivitaHamiltonian μ c (Function.update s 3 t))
      (s 3 + 2 * (s 0 ^ 2 + s 1 ^ 2) * s 0 - μ * s 0) (s 3) := by
  have e : (fun t : ℝ => leviCivitaHamiltonian μ c (Function.update s 3 t)) =
      fun t => (s 2 ^ 2 + t ^ 2) / 2 + c * (s 0 ^ 2 + s 1 ^ 2) - (1 - μ) / 2
        + 2 * (s 0 ^ 2 + s 1 ^ 2) * (s 0 * t - s 1 * s 2) - μ * (s 0 * t + s 1 * s 2)
        - μ * (s 0 ^ 2 + s 1 ^ 2) / Real.sqrt (secondCollisionDistanceSq s) := by
    funext t
    simp [leviCivitaHamiltonian, wNormSq, zNormSq, secondCollisionDistanceSq, Function.update]
  rw [e]
  have hx := hasDerivAt_id' (s 3)
  have := ((((((hx.fun_pow 2).const_add (s 2 ^ 2)).div_const 2).add_const (c * (s 0 ^ 2 + s 1 ^ 2))).sub_const
    ((1 - μ) / 2)).fun_add (((hx.const_mul (s 0)).sub_const (s 1 * s 2)).const_mul
      (2 * (s 0 ^ 2 + s 1 ^ 2)))).fun_sub (((hx.const_mul (s 0)).add_const (s 1 * s 2)).const_mul μ)
    |>.sub_const (μ * (s 0 ^ 2 + s 1 ^ 2) / Real.sqrt (secondCollisionDistanceSq s))
  refine this.congr_deriv ?_
  simp; try ring

/-- Explicit Hamiltonian vector field of the regularized Hamiltonian. -/
private lemma K_hvf (μ c : ℝ) (s : Phase) (hD : 0 < secondCollisionDistanceSq s) :
    hamiltonianVectorField (leviCivitaHamiltonian μ c) s =
      ![s 2 - 2 * (s 0 ^ 2 + s 1 ^ 2) * s 1 - μ * s 1,
        s 3 + 2 * (s 0 ^ 2 + s 1 ^ 2) * s 0 - μ * s 0,
        -(2 * c * s 0 + 4 * s 0 * (s 0 * s 3 - s 1 * s 2) + 2 * (s 0 ^ 2 + s 1 ^ 2) * s 3
          - μ * s 3 - μ * (2 * s 0 / Real.sqrt (secondCollisionDistanceSq s)
            - 4 * (s 0 ^ 2 + s 1 ^ 2) * s 0 * (2 * (s 0 ^ 2 + s 1 ^ 2) - 1) /
              Real.sqrt (secondCollisionDistanceSq s) ^ 3)),
        -(2 * c * s 1 + 4 * s 1 * (s 0 * s 3 - s 1 * s 2) - 2 * (s 0 ^ 2 + s 1 ^ 2) * s 2
          - μ * s 2 - μ * (2 * s 1 / Real.sqrt (secondCollisionDistanceSq s)
            - 4 * (s 0 ^ 2 + s 1 ^ 2) * s 1 * (2 * (s 0 ^ 2 + s 1 ^ 2) + 1) /
              Real.sqrt (secondCollisionDistanceSq s) ^ 3))] := by
  have hd := K_differentiableAt μ c s hD
  unfold hamiltonianVectorField
  rw [partial_derivative_eq_update_deriv _ _ _ hd, partial_derivative_eq_update_deriv _ _ _ hd,
    partial_derivative_eq_update_deriv _ _ _ hd, partial_derivative_eq_update_deriv _ _ _ hd,
    (K_line0 μ c s hD).deriv, (K_line1 μ c s hD).deriv, (K_line2 μ c s).deriv, (K_line3 μ c s).deriv]

private lemma flow_line_hasDerivAt' (μ c : ℝ) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (x : LeftEnergyState μ c) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ((φ u x : LeftEnergyState μ c) : Phase))
      (hamiltonianVectorField (leviCivitaHamiltonian μ c)
        ((φ t x : LeftEnergyState μ c) : Phase)) t := by
  have h0 : HasDerivAt (fun u : ℝ => ((φ u (φ t x) : LeftEnergyState μ c) : Phase))
      (hamiltonianVectorField (leviCivitaHamiltonian μ c)
        ((φ t x : LeftEnergyState μ c) : Phase)) (t - t) := by
    rw [sub_self]; exact hφ (φ t x)
  have h := HasDerivAt.comp_sub_const t t h0
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [← Flow.map_add]; congr 1; ring

private lemma mem_locus' {μ c : ℝ} (x : LeftEnergyState μ c) : (x : Phase) ∈ regularEnergyLocus μ c :=
  connectedComponentIn_subset _ _ x.2

/-- coordinate derivatives along a flow line -/
private lemma flow_coords (μ c : ℝ) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (x : LeftEnergyState μ c) (t : ℝ) :
    let s := ((φ t x : LeftEnergyState μ c) : Phase)
    let N := Real.sqrt (secondCollisionDistanceSq s)
    HasDerivAt (fun u : ℝ => ((φ u x : LeftEnergyState μ c) : Phase) 0)
        (s 2 - 2 * (s 0 ^ 2 + s 1 ^ 2) * s 1 - μ * s 1) t ∧
    HasDerivAt (fun u : ℝ => ((φ u x : LeftEnergyState μ c) : Phase) 1)
        (s 3 + 2 * (s 0 ^ 2 + s 1 ^ 2) * s 0 - μ * s 0) t ∧
    HasDerivAt (fun u : ℝ => ((φ u x : LeftEnergyState μ c) : Phase) 2)
        (-(2 * c * s 0 + 4 * s 0 * (s 0 * s 3 - s 1 * s 2) + 2 * (s 0 ^ 2 + s 1 ^ 2) * s 3
          - μ * s 3 - μ * (2 * s 0 / N
            - 4 * (s 0 ^ 2 + s 1 ^ 2) * s 0 * (2 * (s 0 ^ 2 + s 1 ^ 2) - 1) / N ^ 3))) t ∧
    HasDerivAt (fun u : ℝ => ((φ u x : LeftEnergyState μ c) : Phase) 3)
        (-(2 * c * s 1 + 4 * s 1 * (s 0 * s 3 - s 1 * s 2) - 2 * (s 0 ^ 2 + s 1 ^ 2) * s 2
          - μ * s 2 - μ * (2 * s 1 / N
            - 4 * (s 0 ^ 2 + s 1 ^ 2) * s 1 * (2 * (s 0 ^ 2 + s 1 ^ 2) + 1) / N ^ 3))) t := by
  intro s N
  have h := flow_line_hasDerivAt' μ c φ hφ x t
  rw [K_hvf μ c _ (mem_locus' (φ t x)).2] at h
  have hc := hasDerivAt_pi.1 h
  exact ⟨by simpa using hc 0, by simpa using hc 1, by simpa using hc 2, by simpa using hc 3⟩

/-- the horizontal relative position moves with the Jacobi horizontal velocity -/
private lemma xrel_hasDerivAt (μ c : ℝ) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (x : LeftEnergyState μ c) (t : ℝ) :
    let s := ((φ t x : LeftEnergyState μ c) : Phase)
    HasDerivAt (fun u : ℝ => relativePosition μ ((φ u x : LeftEnergyState μ c) : Phase) 0)
      (4 * (s 0 * s 2 - s 1 * s 3) - 16 * (s 0 ^ 2 + s 1 ^ 2) * s 0 * s 1) t := by
  intro s
  obtain ⟨h0, h1, -, -⟩ := flow_coords μ c φ hφ x t
  have e : (fun u : ℝ => relativePosition μ ((φ u x : LeftEnergyState μ c) : Phase) 0) =
      fun u => 2 * (((φ u x : LeftEnergyState μ c) : Phase) 0 ^ 2 -
        ((φ u x : LeftEnergyState μ c) : Phase) 1 ^ 2) := by
    funext u; simp [relativePosition, leviCivitaPosition]
  rw [e]
  have := ((h0.fun_pow 2).fun_sub (h1.fun_pow 2)).const_mul 2
  refine this.congr_deriv ?_
  simp only [s]; ring

private noncomputable def Vx (s : Phase) : ℝ := (s 2 * s 0 - s 3 * s 1) / (s 0 ^ 2 + s 1 ^ 2) - 4 * s 0 * s 1

private noncomputable def Vy (μ : ℝ) (s : Phase) : ℝ :=
  (s 2 * s 1 + s 3 * s 0) / (s 0 ^ 2 + s 1 ^ 2) + 2 * (s 0 ^ 2 - s 1 ^ 2) - μ

/-- the Jacobi potential force components at the physical position of a Levi-Civita state -/
private noncomputable def Omx (μ : ℝ) (s : Phase) : ℝ :=
  (2 * (s 0 ^ 2 - s 1 ^ 2) - μ) -
    (1 - μ) * (2 * (s 0 ^ 2 - s 1 ^ 2) - μ + μ) /
      Real.sqrt ((2 * (s 0 ^ 2 - s 1 ^ 2) - μ + μ) ^ 2 + (4 * s 0 * s 1) ^ 2) ^ 3 -
    μ * (2 * (s 0 ^ 2 - s 1 ^ 2) - μ - 1 + μ) /
      Real.sqrt ((2 * (s 0 ^ 2 - s 1 ^ 2) - μ - 1 + μ) ^ 2 + (4 * s 0 * s 1) ^ 2) ^ 3

-- ===== Solutions.Abstract =====




-- ===== Solutions.CM7 =====
/-- Along a far arc the horizontal relative position is strictly increasing. -/
private lemma far_arc_mono (μ c : ℝ) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (x : LeftEnergyState μ c) (τ : ℝ)
    (h : IsFarShootingArc φ x τ) :
    StrictMonoOn
      (fun u : ℝ => relativePosition μ ((φ u x : LeftEnergyState μ c) : Phase) 0) (Icc 0 τ) := by
  obtain ⟨hτ, hlow, -, -, hv⟩ := h
  have hxd : ∀ t, HasDerivAt (fun u => relativePosition μ ((φ u x : LeftEnergyState μ c) : Phase) 0) _ t :=
    fun t => xrel_hasDerivAt μ c φ hφ x t
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (hxd t).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(hxd t).deriv]
  have hy := hlow t ht
  have hvt := hv t ⟨ht.1, ht.2.le⟩
  generalize ((φ t x : LeftEnergyState μ c) : Phase) = s at hy hvt ⊢
  simp only [relativePosition, leviCivitaPosition, Matrix.cons_val_one, Matrix.head_cons] at hy
  have h0 : s 0 ≠ 0 := by rintro h; rw [h] at hy; simp at hy
  have hP : 0 < s 0 ^ 2 + s 1 ^ 2 := by positivity
  simp only [jacobiVelocity, leviCivitaToJacobi, leviCivitaPosition, leviCivitaMomentum, zNormSq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at hvt
  have e : 4 * (s 0 * s 2 - s 1 * s 3) - 16 * (s 0 ^ 2 + s 1 ^ 2) * s 0 * s 1 =
      4 * (s 0 ^ 2 + s 1 ^ 2) *
        ((s 2 * s 0 - s 3 * s 1) / (s 0 ^ 2 + s 1 ^ 2) - 4 * s 0 * s 1) := by
    field_simp; ring
  rw [e]; positivity


attribute [local irreducible] Omx Vy Vx zNormSq in
-- ===== Solutions.CM29 =====
/-! Birkhoff's identity (59): the angular momentum about the primary along far arcs. -/

-- ===== Solutions.CM36 =====
/-- The position velocity of a state is non-zero. -/
private def Moving (μ : ℝ) (s : Phase) : Prop :=
  ¬ (s 2 - 2 * (s 0 ^ 2 + s 1 ^ 2) * s 1 - μ * s 1 = 0 ∧
    s 3 + 2 * (s 0 ^ 2 + s 1 ^ 2) * s 0 - μ * s 0 = 0)

private lemma Moving.neg {μ : ℝ} {s : Phase} (h : Moving μ s) : Moving μ (-s) := by
  rintro ⟨h0, h1⟩
  apply h
  simp only [Pi.neg_apply] at h0 h1
  constructor <;> nlinarith

private lemma moving_of_velocity {μ : ℝ} {s : Phase} (h : 0 < jacobiVelocity (leviCivitaToJacobi μ s) 0) :
    Moving μ s := by
  rintro ⟨h0, h1⟩
  simp only [jacobiVelocity, leviCivitaToJacobi, leviCivitaPosition, leviCivitaMomentum,
      zNormSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  have e2 : s 2 = 2 * (s 0 ^ 2 + s 1 ^ 2) * s 1 + μ * s 1 := by linarith
  have e3 : s 3 = μ * s 0 - 2 * (s 0 ^ 2 + s 1 ^ 2) * s 0 := by linarith
  by_cases hz : s 0 ^ 2 + s 1 ^ 2 = 0
  · have a0 : s 0 = 0 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]
    rw [hz, a0] at h; simp at h
  · have : (s 2 * s 0 - s 3 * s 1) / (s 0 ^ 2 + s 1 ^ 2) = 4 * s 0 * s 1 := by
      rw [e2, e3, div_eq_iff hz]; ring
    rw [this] at h; linarith

/-- A state of the component at which a square minus a locally non-negative function vanishes. -/
private lemma no_rest_aux (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (s : Phase) (hs : s ∈ leftEnergyComponent μ c) (h : ℝ → ℝ) (R : ℝ → ℝ)
    (hd : DifferentiableAt ℝ h 1) (h1 : h 1 = 0)
    (hK : ∀ t, leviCivitaHamiltonian μ c (t • s) = h t ^ 2 / 2 - R t / 2)
    (hR : ∀ᶠ t in 𝓝 (1 : ℝ), 0 ≤ R t) : R 1 ≠ 0 := by
  intro hR1
  have hpos := left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc s hs
  have hD := (connectedComponentIn_subset _ _ hs).2
  have hl : HasDerivAt (fun t : ℝ => t • s) s 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const s
  have hK1 : HasDerivAt (fun t : ℝ => leviCivitaHamiltonian μ c (t • s))
      (fderiv ℝ (leviCivitaHamiltonian μ c) s s) 1 :=
    (K_differentiableAt μ c s hD).hasFDerivAt.comp_hasDerivAt_of_eq 1 hl (one_smul _ _).symm
  have h2 := hK1.sub ((hd.hasDerivAt.pow 2).div_const 2)
  have hmax : IsLocalMax ((fun t : ℝ => leviCivitaHamiltonian μ c (t • s)) -
      fun t => (h ^ 2) t / 2) 1 := by
    filter_upwards [hR] with t ht
    simp only [Pi.sub_apply, Pi.pow_apply, hK, hR1, h1]
    linarith
  have := hmax.hasDerivAt_eq_zero h2
  rw [h1] at this
  simp at this
  linarith

private lemma near_no_rest (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hmem : ∀ᶠ r in 𝓝 r₀, nearShootingStart μ c r ∈ leftEnergyComponent μ c) :
    Moving μ (nearShootingStart μ c r₀) := by
  set R : ℝ → ℝ := fun r => (1 - μ) + r ^ 2 * ((2 * r ^ 2 - μ) ^ 2 + 2 * μ / |2 * r ^ 2 - 1| - 2 * c)
    with hR
  have hKf : ∀ r w : ℝ, leviCivitaHamiltonian μ c ![r, 0, 0, w] =
      (w + r * (2 * r ^ 2 - μ)) ^ 2 / 2 - R r / 2 := by
    intro r w
    have e : Real.sqrt (secondCollisionDistanceSq ![r, 0, 0, w]) = |2 * r ^ 2 - 1| := by
      rw [← Real.sqrt_sq_eq_abs]; congr 1; simp [secondCollisionDistanceSq]
    simp only [leviCivitaHamiltonian, e, hR]
    simp [wNormSq, zNormSq]; ring
  have hs := hmem.self_of_nhds
  have hnn : ∀ r, nearShootingStart μ c r ∈ leftEnergyComponent μ c → 0 ≤ R r := by
    intro r hr
    have h0 := (connectedComponentIn_subset _ _ hr).1
    simp only [nearShootingStart] at h0
    rw [hKf] at h0
    by_contra hneg
    push Not at hneg
    have : Real.sqrt (R r) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
    simp only [hR] at this h0 hneg
    rw [this] at h0
    nlinarith
  rintro ⟨-, h1⟩
  have h1' : Real.sqrt (R r₀) = 0 := by
    simp [nearShootingStart] at h1
    simp only [hR]; linarith
  have hR0 : R r₀ = 0 := (Real.sqrt_eq_zero (hnn _ hs)).1 h1'
  have hst : nearShootingStart μ c r₀ = ![r₀, 0, 0, -(r₀ * (2 * r₀ ^ 2 - μ))] := by
    simp only [hR] at h1'
    simp only [nearShootingStart, h1', zero_sub]
  refine no_rest_aux μ c hμ0 hμ1 hc _ hs
    (fun t => t * -(r₀ * (2 * r₀ ^ 2 - μ)) + (t * r₀) * (2 * (t * r₀) ^ 2 - μ)) (fun t => R (t * r₀))
    (by fun_prop) (by simp) (fun t => ?_) ?_ (by simpa using hR0)
  · rw [hst, ← hKf]; congr 1; ext i; fin_cases i <;> simp
  · have hct : Tendsto (fun t : ℝ => t * r₀) (𝓝 1) (𝓝 r₀) := by
      have : Continuous fun t : ℝ => t * r₀ := by fun_prop
      simpa using this.tendsto 1
    filter_upwards [hct.eventually hmem] with t ht using hnn _ ht

private lemma far_no_rest (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hmem : ∀ᶠ r in 𝓝 r₀, farShootingStart μ c r ∈ leftEnergyComponent μ c) :
    Moving μ (farShootingStart μ c r₀) := by
  set R : ℝ → ℝ := fun r => (1 - μ) + r ^ 2 * ((2 * r ^ 2 + μ) ^ 2 + 2 * μ / (1 + 2 * r ^ 2) - 2 * c)
    with hR
  have hKf : ∀ r w : ℝ, leviCivitaHamiltonian μ c ![0, r, w, 0] =
      (w - r * (2 * r ^ 2 + μ)) ^ 2 / 2 - R r / 2 := by
    intro r w
    have e : Real.sqrt (secondCollisionDistanceSq ![0, r, w, 0]) = 1 + 2 * r ^ 2 := by
      rw [show secondCollisionDistanceSq ![0, r, w, 0] = (1 + 2 * r ^ 2) ^ 2 by
        simp [secondCollisionDistanceSq]; ring]
      exact Real.sqrt_sq (by positivity)
    simp only [leviCivitaHamiltonian, e, hR]
    simp [wNormSq, zNormSq]; ring
  have hs := hmem.self_of_nhds
  have hnn : ∀ r, farShootingStart μ c r ∈ leftEnergyComponent μ c → 0 ≤ R r := by
    intro r hr
    have h0 := (connectedComponentIn_subset _ _ hr).1
    simp only [farShootingStart] at h0
    rw [hKf] at h0
    by_contra hneg
    push Not at hneg
    have : Real.sqrt (R r) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
    simp only [hR] at this h0 hneg
    rw [this] at h0
    nlinarith
  rintro ⟨h1, -⟩
  have h1' : Real.sqrt (R r₀) = 0 := by
    simp [farShootingStart] at h1
    simp only [hR]; linarith
  have hR0 : R r₀ = 0 := (Real.sqrt_eq_zero (hnn _ hs)).1 h1'
  have hst : farShootingStart μ c r₀ = ![0, r₀, r₀ * (2 * r₀ ^ 2 + μ), 0] := by
    simp only [hR] at h1'
    simp only [farShootingStart, h1', sub_zero]
  refine no_rest_aux μ c hμ0 hμ1 hc _ hs
    (fun t => t * (r₀ * (2 * r₀ ^ 2 + μ)) - (t * r₀) * (2 * (t * r₀) ^ 2 + μ)) (fun t => R (t * r₀))
    (by fun_prop) (by simp) (fun t => ?_) ?_ (by simpa using hR0)
  · rw [hst, ← hKf]; congr 1; ext i; fin_cases i <;> simp
  · have hct : Tendsto (fun t : ℝ => t * r₀) (𝓝 1) (𝓝 r₀) := by
      have : Continuous fun t : ℝ => t * r₀ := by fun_prop
      simpa using this.tendsto 1
    filter_upwards [hct.eventually hmem] with t ht using hnn _ ht

private lemma first_bad_parameter (G : ℝ → Prop)
    (hopen : ∀ r₀ > 0, G r₀ → ∃ δ > 0, ∀ r : ℝ, |r - r₀| < δ → G r)
    (hsmall : ∃ ε > 0, ∀ r ∈ Ioo 0 ε, G r) (R : ℝ) (hR : 0 < R) (hbadR : ¬ G R) :
    ∃ b > 0, (∀ r ∈ Ioo 0 b, G r) ∧ ¬ G b := by
  obtain ⟨ε, hε, hεG⟩ := hsmall
  set A : Set ℝ := {b' | 0 < b' ∧ ∀ r ∈ Ioo 0 b', G r} with hA
  have hεA : ε ∈ A := ⟨hε, hεG⟩
  have hbdd : BddAbove A := by
    refine ⟨R, fun b' hb' => ?_⟩
    by_contra h
    push Not at h
    exact hbadR (hb'.2 R ⟨hR, h⟩)
  set b := sSup A
  have hεb : ε ≤ b := le_csSup hbdd hεA
  have hgood : ∀ r ∈ Ioo 0 b, G r := by
    intro r hr
    obtain ⟨b', hb', hrb'⟩ := exists_lt_of_lt_csSup ⟨ε, hεA⟩ hr.2
    exact hb'.2 r ⟨hr.1, hrb'⟩
  refine ⟨b, lt_of_lt_of_le hε hεb, hgood, fun hGb => ?_⟩
  obtain ⟨δ, hδ, hδG⟩ := hopen b (lt_of_lt_of_le hε hεb) hGb
  have hmem : b + δ / 2 ∈ A := by
    refine ⟨by linarith, fun r hr => ?_⟩
    rcases lt_or_ge r b with h | h
    · exact hgood r ⟨hr.1, h⟩
    · exact hδG r (by rw [abs_lt]; constructor <;> linarith [hr.2])
  have := le_csSup hbdd hmem
  linarith

private lemma nearStart_coords (μ c r : ℝ) :
    nearShootingStart μ c r 0 = r ∧ nearShootingStart μ c r 1 = 0 ∧
      nearShootingStart μ c r 2 = 0 := by
  simp [nearShootingStart]

private lemma near_arc_unique {μ c : ℝ} (φ : Flow ℝ (LeftEnergyState μ c)) (x : LeftEnergyState μ c)
    (τ₁ τ₂ : ℝ) (h₁ : IsNearShootingArc φ x τ₁) (h₂ : IsNearShootingArc φ x τ₂) : τ₁ = τ₂ := by
  rcases lt_trichotomy τ₁ τ₂ with h | h | h
  · have := (h₂.2.1 (-τ₁) ⟨by linarith, by linarith [h₁.1]⟩).1
    rw [h₁.2.2.2] at this; exact absurd this (lt_irrefl 0)
  · exact h
  · have := (h₁.2.1 (-τ₂) ⟨by linarith, by linarith [h₂.1]⟩).1
    rw [h₂.2.2.2] at this; exact absurd this (lt_irrefl 0)

private theorem near_crossing (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ b : ℝ, 0 < b ∧ ∃ α : ℝ, -1 ≤ α ∧ α < -(Real.sqrt 2 / 2) ∧
      ∃ S : ℝ → LeftEnergyState μ c, ∃ T : ℝ → ℝ,
        ContinuousOn (fun r : ℝ =>
          shootingCoordinates μ ((φ (-T r) (S r) : LeftEnergyState μ c) : Phase)) (Set.Ioo 0 b) ∧
        Filter.Tendsto (fun r : ℝ =>
          shootingCoordinates μ ((φ (-T r) (S r) : LeftEnergyState μ c) : Phase))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 2 / 2, 0)) ∧
        Filter.Tendsto (fun r : ℝ =>
          shootingCoordinates μ ((φ (-T r) (S r) : LeftEnergyState μ c) : Phase))
          (nhdsWithin b (Set.Iio b)) (nhds (α, 0)) ∧
        ∀ r ∈ Set.Ioo 0 b,
          ((S r : LeftEnergyState μ c) : Phase) 1 = 0 ∧
          ((S r : LeftEnergyState μ c) : Phase) 2 = 0 ∧
          ((S r : LeftEnergyState μ c) : Phase) 0 ≠ 0 ∧
          0 < T r ∧
          (∀ t ∈ Set.Ioo (-T r) 0,
            0 < relativePosition μ ((φ t (S r) : LeftEnergyState μ c) : Phase) 0 ∧
            relativePosition μ ((φ t (S r) : LeftEnergyState μ c) : Phase) 1 < 0) ∧
          relativePosition μ ((φ (-T r) (S r) : LeftEnergyState μ c) : Phase) 1 < 0 ∧
          relativePosition μ ((φ (-T r) (S r) : LeftEnergyState μ c) : Phase) 0 = 0 ∧
          Moving μ ((S r : LeftEnergyState μ c) : Phase) := by
  set G : ℝ → Prop := fun r => ∃ x : LeftEnergyState μ c,
    (x : Phase) = nearShootingStart μ c r ∧ ∃ τ : ℝ, IsNearShootingArc φ x τ with hG
  have hopen : ∀ r₀ > 0, G r₀ → ∃ δ > 0, ∀ r : ℝ, |r - r₀| < δ → G r := by
    rintro r₀ hr₀ ⟨x₀, hx₀, τ₀, harc⟩
    obtain ⟨δ, hδ, h⟩ := birkhoff_near_arc_continuity μ c hμ0 hμ1 hc φ hφ r₀ hr₀ x₀ τ₀ hx₀ harc 1
      one_pos
    exact ⟨δ, hδ, fun r hr => by
      obtain ⟨x, hx, τ, hτ, -⟩ := h r hr
      exact ⟨x, hx, τ, hτ⟩⟩
  obtain ⟨ε, hε, hεG, hlim0⟩ := birkhoff_near_arc_small μ c hμ0 hμ1 hc φ hφ
  have hbad1 : ¬ G 1 := by
    rintro ⟨x, hx, -⟩
    obtain ⟨ρ, hρ, hbound⟩ := left_component_position_radius_lt_one μ c hμ0 hμ1 hc
    have := hbound x x.2
    rw [hx] at this
    simp [leviCivitaPosition, nearShootingStart] at this
    nlinarith
  obtain ⟨b, hb, hgood, hbadb⟩ := first_bad_parameter G hopen ⟨ε, hε, hεG⟩ 1 one_pos hbad1
  obtain ⟨α, hα1, hα2, hlimb⟩ := birkhoff_near_arc_end_weak μ c hμ0 hμ1 hc φ hφ b hb hgood hbadb
  have : Nonempty (LeftEnergyState μ c) :=
    ⟨⟨_, leftCollisionPoint_mem_leftEnergyComponent μ c hμ0 hμ1⟩⟩
  set S : ℝ → LeftEnergyState μ c := fun r => Classical.epsilon (fun x : LeftEnergyState μ c =>
    (x : Phase) = nearShootingStart μ c r ∧ ∃ τ : ℝ, IsNearShootingArc φ x τ) with hS
  set T : ℝ → ℝ := fun r => Classical.epsilon (fun τ : ℝ => IsNearShootingArc φ (S r) τ) with hT
  have hST : ∀ r, G r → (S r : Phase) = nearShootingStart μ c r ∧ IsNearShootingArc φ (S r) (T r) := by
    intro r hr
    have h1 := Classical.epsilon_spec (p := fun x : LeftEnergyState μ c =>
      (x : Phase) = nearShootingStart μ c r ∧ ∃ τ : ℝ, IsNearShootingArc φ x τ) hr
    exact ⟨h1.1, Classical.epsilon_spec (p := fun τ : ℝ => IsNearShootingArc φ (S r) τ) h1.2⟩
  -- identify any realization with the chosen one
  have hid : ∀ r, G r → ∀ x : LeftEnergyState μ c, ∀ τ : ℝ,
      (x : Phase) = nearShootingStart μ c r → IsNearShootingArc φ x τ → x = S r ∧ τ = T r := by
    intro r hr x τ hx harc
    obtain ⟨h1, h2⟩ := hST r hr
    have hxS : x = S r := Subtype.ext (hx.trans h1.symm)
    subst hxS
    exact ⟨rfl, near_arc_unique φ _ τ (T r) harc h2⟩
  set F : ℝ → ℝ × ℝ := fun r =>
    shootingCoordinates μ ((φ (-T r) (S r) : LeftEnergyState μ c) : Phase) with hF
  refine ⟨b, hb, α, hα1, hα2, S, T, ?_, ?_, ?_, ?_⟩
  · intro r₀ hr₀
    rw [Metric.continuousWithinAt_iff]
    intro e he
    obtain ⟨h1, h2⟩ := hST r₀ (hgood r₀ hr₀)
    obtain ⟨δ, hδ, h⟩ := birkhoff_near_arc_continuity μ c hμ0 hμ1 hc φ hφ r₀ hr₀.1 (S r₀) (T r₀)
      h1 h2 e he
    refine ⟨δ, hδ, fun r hr hdist => ?_⟩
    obtain ⟨x, hx, τ, harc, hd⟩ := h r (by rwa [Real.dist_eq] at hdist)
    obtain ⟨rfl, rfl⟩ := hid r (hgood r hr) x τ hx harc
    exact hd
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro e he
    obtain ⟨δ, hδ, h⟩ := hlim0 e he
    refine ⟨min δ ε, lt_min hδ hε, fun r hr hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hdist
    have hrε : r < ε := lt_of_lt_of_le hdist (min_le_right _ _)
    obtain ⟨h1, h2⟩ := hST r (hεG r ⟨hr, hrε⟩)
    exact h r ⟨hr, lt_of_lt_of_le hdist (min_le_left _ _)⟩ (S r) (T r) h1 h2
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro e he
    obtain ⟨δ, hδ, h⟩ := hlimb e he
    refine ⟨min δ b, lt_min hδ hb, fun r hr hdist => ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by simpa using hr)] at hdist
    have hr0 : 0 < r := by linarith [min_le_right δ b]
    obtain ⟨h1, h2⟩ := hST r (hgood r ⟨hr0, hr⟩)
    exact h r ⟨by linarith [min_le_left δ b], hr⟩ (S r) (T r) h1 h2
  · intro r hr
    obtain ⟨h1, h2⟩ := hST r (hgood r hr)
    obtain ⟨c0, c1, c2⟩ := nearStart_coords μ c r
    refine ⟨by rw [h1]; exact c1, by rw [h1]; exact c2, by rw [h1, c0]; exact hr.1.ne', h2.1,
      h2.2.1, h2.2.2.1, h2.2.2.2, ?_⟩
    obtain ⟨δ, hδ, h⟩ := hopen r hr.1 (hgood r hr)
    rw [h1]
    refine near_no_rest μ c hμ0 hμ1 hc r hr.1 (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun r' hr' => ?_⟩)
    obtain ⟨x, hx, -⟩ := h r' (by rwa [Real.dist_eq] at hr')
    rw [← hx]; exact x.2

private lemma farStart_coords (μ c r : ℝ) :
    farShootingStart μ c r 0 = 0 ∧ farShootingStart μ c r 1 = r ∧
      farShootingStart μ c r 3 = 0 := by
  simp [farShootingStart]


private lemma far_arc_unique (μ c : ℝ) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (x : LeftEnergyState μ c)
    (τ₁ τ₂ : ℝ) (h₁ : IsFarShootingArc φ x τ₁) (h₂ : IsFarShootingArc φ x τ₂) : τ₁ = τ₂ := by
  rcases lt_trichotomy τ₁ τ₂ with h | h | h
  · have := far_arc_mono μ c φ hφ x τ₂ h₂ ⟨h₁.1.le, h.le⟩ ⟨h₂.1.le, le_refl _⟩ h
    simp only at this; rw [h₁.2.2.2.1, h₂.2.2.2.1] at this; exact absurd this (lt_irrefl 0)
  · exact h
  · have := far_arc_mono μ c φ hφ x τ₁ h₁ ⟨h₂.1.le, h.le⟩ ⟨h₁.1.le, le_refl _⟩ h
    simp only at this; rw [h₁.2.2.2.1, h₂.2.2.2.1] at this; exact absurd this (lt_irrefl 0)


private theorem far_crossing_curve_rest (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ b : ℝ, 0 < b ∧ ∃ E : ℝ × ℝ, ∃ S : ℝ → LeftEnergyState μ c, ∃ T : ℝ → ℝ,
      ContinuousOn (fun r : ℝ =>
        shootingCoordinates μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase)) (Set.Ioo 0 b) ∧
      Filter.Tendsto (fun r : ℝ =>
        shootingCoordinates μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Real.sqrt 2 / 2), 0)) ∧
      (((((E.1 = -1 ∨ E.1 = 1) ∧ 0 < E.2) ∨ (E.2 = 0 ∧ Real.sqrt 2 / 2 < E.1)) ∧
        Filter.Tendsto (fun r : ℝ =>
          shootingCoordinates μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase))
          (nhdsWithin b (Set.Iio b)) (nhds E)) ∨
       (0 < E.2 ∧
        (∀ s : LeftEnergyState μ c, relativePosition μ (s : Phase) 0 = 0 →
          relativePosition μ (s : Phase) 1 < 0 →
          0 < jacobiVelocity (leviCivitaToJacobi μ (s : Phase)) 0 →
          -relativePosition μ (s : Phase) 1 < E.2) ∧
        Filter.Tendsto (fun r : ℝ =>
          (shootingCoordinates μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase)).2)
          (nhdsWithin b (Set.Iio b)) (nhds E.2))) ∧
      ∀ r ∈ Set.Ioo 0 b,
        ((S r : LeftEnergyState μ c) : Phase) 0 = 0 ∧
        ((S r : LeftEnergyState μ c) : Phase) 3 = 0 ∧
        ((S r : LeftEnergyState μ c) : Phase) 1 ≠ 0 ∧
        0 < T r ∧
        (∀ u ∈ Set.Ioo 0 (T r),
          relativePosition μ ((φ u (S r) : LeftEnergyState μ c) : Phase) 1 < 0) ∧
        relativePosition μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase) 1 < 0 ∧
        StrictMonoOn
          (fun u : ℝ => relativePosition μ ((φ u (S r) : LeftEnergyState μ c) : Phase) 0)
          (Set.Icc 0 (T r)) ∧
        relativePosition μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase) 0 = 0 ∧
        0 < jacobiVelocity
          (leviCivitaToJacobi μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase)) 0 ∧
        ∀ u ∈ Set.Icc 0 (T r), Moving μ ((φ u (S r) : LeftEnergyState μ c) : Phase) := by
  set G : ℝ → Prop := fun r => ∃ x : LeftEnergyState μ c,
    (x : Phase) = farShootingStart μ c r ∧ ∃ τ : ℝ, IsFarShootingArc φ x τ with hG
  have hopen : ∀ r₀ > 0, G r₀ → ∃ δ > 0, ∀ r : ℝ, |r - r₀| < δ → G r := by
    rintro r₀ hr₀ ⟨x₀, hx₀, τ₀, harc⟩
    obtain ⟨δ, hδ, h⟩ := birkhoff_far_arc_continuity μ c hμ0 hμ1 hc φ hφ r₀ hr₀ x₀ τ₀ hx₀ harc 1
      one_pos
    exact ⟨δ, hδ, fun r hr => by
      obtain ⟨x, hx, τ, hτ, -⟩ := h r hr
      exact ⟨x, hx, τ, hτ⟩⟩
  obtain ⟨ε, hε, hεG, hlim0⟩ := birkhoff_far_arc_small μ c hμ0 hμ1 hc φ hφ
  have hbad1 : ¬ G 1 := by
    rintro ⟨x, hx, -⟩
    obtain ⟨ρ, hρ, hbound⟩ := left_component_position_radius_lt_one μ c hμ0 hμ1 hc
    have := hbound x x.2
    rw [hx] at this
    simp [leviCivitaPosition, farShootingStart] at this
    nlinarith
  obtain ⟨b, hb, hgood, hbadb⟩ := first_bad_parameter G hopen ⟨ε, hε, hεG⟩ 1 one_pos hbad1
  obtain ⟨E, hEcase⟩ := birkhoff_far_arc_end_rest μ c hμ0 hμ1 hc φ hφ b hb hgood hbadb
  have : Nonempty (LeftEnergyState μ c) :=
    ⟨⟨_, leftCollisionPoint_mem_leftEnergyComponent μ c hμ0 hμ1⟩⟩
  set S : ℝ → LeftEnergyState μ c := fun r => Classical.epsilon (fun x : LeftEnergyState μ c =>
    (x : Phase) = farShootingStart μ c r ∧ ∃ τ : ℝ, IsFarShootingArc φ x τ) with hS
  set T : ℝ → ℝ := fun r => Classical.epsilon (fun τ : ℝ => IsFarShootingArc φ (S r) τ) with hT
  have hST : ∀ r, G r → (S r : Phase) = farShootingStart μ c r ∧ IsFarShootingArc φ (S r) (T r) := by
    intro r hr
    have h1 := Classical.epsilon_spec (p := fun x : LeftEnergyState μ c =>
      (x : Phase) = farShootingStart μ c r ∧ ∃ τ : ℝ, IsFarShootingArc φ x τ) hr
    exact ⟨h1.1, Classical.epsilon_spec (p := fun τ : ℝ => IsFarShootingArc φ (S r) τ) h1.2⟩
  have hid : ∀ r, G r → ∀ x : LeftEnergyState μ c, ∀ τ : ℝ,
      (x : Phase) = farShootingStart μ c r → IsFarShootingArc φ x τ → x = S r ∧ τ = T r := by
    intro r hr x τ hx harc
    obtain ⟨h1, h2⟩ := hST r hr
    have hxS : x = S r := Subtype.ext (hx.trans h1.symm)
    subst hxS
    exact ⟨rfl, far_arc_unique μ c φ hφ _ τ (T r) harc h2⟩
  refine ⟨b, hb, E, S, T, ?_, ?_, ?_, ?_⟩
  · intro r₀ hr₀
    rw [Metric.continuousWithinAt_iff]
    intro e he
    obtain ⟨h1, h2⟩ := hST r₀ (hgood r₀ hr₀)
    obtain ⟨δ, hδ, h⟩ := birkhoff_far_arc_continuity μ c hμ0 hμ1 hc φ hφ r₀ hr₀.1 (S r₀) (T r₀)
      h1 h2 e he
    refine ⟨δ, hδ, fun r hr hdist => ?_⟩
    obtain ⟨x, hx, τ, harc, hd⟩ := h r (by rwa [Real.dist_eq] at hdist)
    obtain ⟨rfl, rfl⟩ := hid r (hgood r hr) x τ hx harc
    exact hd
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro e he
    obtain ⟨δ, hδ, h⟩ := hlim0 e he
    refine ⟨min δ ε, lt_min hδ hε, fun r hr hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hdist
    have hrε : r < ε := lt_of_lt_of_le hdist (min_le_right _ _)
    obtain ⟨h1, h2⟩ := hST r (hεG r ⟨hr, hrε⟩)
    exact h r ⟨hr, lt_of_lt_of_le hdist (min_le_left _ _)⟩ (S r) (T r) h1 h2
  · rcases hEcase with ⟨hE, hlimb⟩ | ⟨hE2, hEb, hlimb⟩
    · refine Or.inl ⟨hE, ?_⟩
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro e he
      obtain ⟨δ, hδ, h⟩ := hlimb e he
      refine ⟨min δ b, lt_min hδ hb, fun r hr hdist => ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by simpa using hr)] at hdist
      have hr0 : 0 < r := by linarith [min_le_right δ b]
      obtain ⟨h1, h2⟩ := hST r (hgood r ⟨hr0, hr⟩)
      exact h r ⟨by linarith [min_le_left δ b], hr⟩ (S r) (T r) h1 h2
    · refine Or.inr ⟨hE2, hEb, ?_⟩
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro e he
      obtain ⟨δ, hδ, h⟩ := hlimb e he
      refine ⟨min δ b, lt_min hδ hb, fun r hr hdist => ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by simpa using hr)] at hdist
      have hr0 : 0 < r := by linarith [min_le_right δ b]
      obtain ⟨h1, h2⟩ := hST r (hgood r ⟨hr0, hr⟩)
      rw [Real.dist_eq]
      exact h r ⟨by linarith [min_le_left δ b], hr⟩ (S r) (T r) h1 h2
  · intro r hr
    obtain ⟨h1, h2⟩ := hST r (hgood r hr)
    obtain ⟨c0, c1, c3⟩ := farStart_coords μ c r
    refine ⟨by rw [h1]; exact c0, by rw [h1]; exact c3, by rw [h1, c1]; exact hr.1.ne', h2.1,
      h2.2.1, h2.2.2.1, far_arc_mono μ c φ hφ _ _ h2, h2.2.2.2.1,
      h2.2.2.2.2 _ ⟨h2.1, le_refl _⟩, fun u hu => ?_⟩
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · obtain ⟨δ, hδ, h⟩ := hopen r hr.1 (hgood r hr)
      rw [← h0, φ.map_zero_apply, h1]
      refine far_no_rest μ c hμ0 hμ1 hc r hr.1 (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun r' hr' => ?_⟩)
      obtain ⟨x, hx, -⟩ := h r' (by rwa [Real.dist_eq] at hr')
      rw [← hx]; exact x.2
    · exact moving_of_velocity (h2.2.2.2.2 u ⟨h0, hu.2⟩)


private lemma curve_of_limits (F : ℝ → ℝ × ℝ) (b : ℝ) (hb : 0 < b) (hF : ContinuousOn F (Ioo 0 b))
    (L R : ℝ × ℝ) (hL : Tendsto F (𝓝[>] 0) (𝓝 L)) (hR : Tendsto F (𝓝[<] b) (𝓝 R)) :
    ∃ Γ : ℝ → ℝ × ℝ, ContinuousOn Γ (Icc (-1) 1) ∧ Γ (-1) = L ∧ Γ 1 = R ∧
      ∀ l ∈ Ioo (-1 : ℝ) 1, b * (1 + l) / 2 ∈ Ioo 0 b ∧ Γ l = F (b * (1 + l) / 2) := by
  set E := extendFrom (Ioo 0 b) F
  have hE : ContinuousOn E (Icc 0 b) := continuousOn_Icc_extendFrom_Ioo hF hL hR
  refine ⟨fun l => E (b * (1 + l) / 2), ?_, ?_, ?_, ?_⟩
  · apply hE.comp (by fun_prop)
    intro l hl
    constructor <;> nlinarith [hl.1, hl.2]
  · simp only; rw [show b * (1 + -1) / 2 = 0 by ring]
    exact eq_lim_at_left_extendFrom_Ioo hb hL
  · simp only; rw [show b * (1 + 1) / 2 = b by ring]
    exact eq_lim_at_right_extendFrom_Ioo hb hR
  · intro l hl
    have hm : b * (1 + l) / 2 ∈ Ioo 0 b := by
      constructor <;> nlinarith [hl.1, hl.2]
    exact ⟨hm, extendFrom_extends hF _ hm⟩

private lemma abs_sine_lt_one (v0 v1 : ℝ) (h : 0 < v0) : |v1 / Real.sqrt (v0 ^ 2 + v1 ^ 2)| < 1 := by
  have hs : |v1| < Real.sqrt (v0 ^ 2 + v1 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hpos : 0 < Real.sqrt (v0 ^ 2 + v1 ^ 2) := lt_of_le_of_lt (abs_nonneg _) hs
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  exact hs

private lemma abs_sine_le_one (v0 v1 : ℝ) : |v1 / Real.sqrt (v0 ^ 2 + v1 ^ 2)| ≤ 1 := by
  rcases eq_or_ne (v0 ^ 2 + v1 ^ 2) 0 with h | h
  · rw [h]; simp
  have hpos : 0 < Real.sqrt (v0 ^ 2 + v1 ^ 2) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm h))
  have hs : |v1| ≤ Real.sqrt (v0 ^ 2 + v1 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact hs

/-- depth below the axis is less than one on the selected component -/
private lemma depth_lt_one (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (s : LeftEnergyState μ c) : -relativePosition μ (s : Phase) 1 < 1 := by
  obtain ⟨ρ, hρ, hbound⟩ := left_component_position_radius_lt_one μ c hμ0 hμ1 hc
  have h := hbound s s.2
  have e : relativePosition μ (s : Phase) 1 = leviCivitaPosition μ (s : Phase) 1 := by
    simp [relativePosition]
  rw [e]
  nlinarith [sq_nonneg (leviCivitaPosition μ (s : Phase) 0 + μ),
    sq_nonneg (leviCivitaPosition μ (s : Phase) 1 + 1)]

private theorem near_family (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ Γ : ℝ → ℝ × ℝ, ∃ α : ℝ, -1 ≤ α ∧ α < -(Real.sqrt 2 / 2) ∧
      ContinuousOn Γ (Set.Icc (-1) 1) ∧
      Γ (-1) = (α, 0) ∧ Γ 1 = (Real.sqrt 2 / 2, 0) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 1,
        -1 ≤ (Γ s).1 ∧ (Γ s).1 ≤ 1 ∧ 0 ≤ (Γ s).2 ∧ (Γ s).2 ≤ 1) ∧
      ∀ s ∈ Set.Ioo (-1 : ℝ) 1, |(Γ s).1| < 1 ∧ 0 < (Γ s).2 ∧
        ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
          (x : Phase) 1 = 0 ∧ (x : Phase) 2 = 0 ∧ (x : Phase) 0 ≠ 0 ∧
          (∀ t ∈ Set.Ioo (-τ) 0,
            relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
          StrictMonoOn
            (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0)
            (Set.Icc (-τ) 0) ∧
          relativePosition μ ((φ (-τ) x : LeftEnergyState μ c) : Phase) 0 = 0 ∧
          0 < jacobiVelocity
            (leviCivitaToJacobi μ ((φ (-τ) x : LeftEnergyState μ c) : Phase)) 0 ∧
          (∀ t ∈ Set.Icc (-τ) 0, Moving μ ((φ t x : LeftEnergyState μ c) : Phase)) ∧
          shootingCoordinates μ ((φ (-τ) x : LeftEnergyState μ c) : Phase) = Γ s := by
  obtain ⟨b, hb, α, hα1, hα2, S, T, hFc, hL, hR, hreal⟩ :=
    near_crossing μ c hμ0 hμ1 hc φ hφ
  obtain ⟨Γ0, hΓ0c, hΓ0m, hΓ0p, hΓ0i⟩ := curve_of_limits _ b hb hFc _ _ hL hR
  have hr2 : Real.sqrt 2 / 2 ≤ 1 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  -- data at an interior parameter
  have key : ∀ l ∈ Ioo (-1 : ℝ) 1, |(Γ0 (-l)).1| < 1 ∧ 0 < (Γ0 (-l)).2 ∧ (Γ0 (-l)).2 < 1 ∧
      ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
          (x : Phase) 1 = 0 ∧ (x : Phase) 2 = 0 ∧ (x : Phase) 0 ≠ 0 ∧
          (∀ t ∈ Set.Ioo (-τ) 0,
            relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
          StrictMonoOn
            (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0)
            (Set.Icc (-τ) 0) ∧
          relativePosition μ ((φ (-τ) x : LeftEnergyState μ c) : Phase) 0 = 0 ∧
          0 < jacobiVelocity
            (leviCivitaToJacobi μ ((φ (-τ) x : LeftEnergyState μ c) : Phase)) 0 ∧
          (∀ t ∈ Set.Icc (-τ) 0, Moving μ ((φ t x : LeftEnergyState μ c) : Phase)) ∧
          shootingCoordinates μ ((φ (-τ) x : LeftEnergyState μ c) : Phase) = Γ0 (-l) := by
    intro l hl
    have hl' : -l ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hl.2], by linarith [hl.1]⟩
    obtain ⟨hm, hval⟩ := hΓ0i (-l) hl'
    obtain ⟨h1, h2, h0, hT, hq, hend, hx, hmv⟩ := hreal _ hm
    obtain ⟨hmono, hv⟩ := birkhoff_near_quadrant_monotone μ c hμ0 hμ1 hc φ hφ _ _ hT h1 h2 h0
      hq hend
    rw [hval]
    refine ⟨?_, ?_, ?_, S _, T _, hT, h1, h2, h0, fun t ht => (hq t ht).2, hmono, hx, hv, ?_, rfl⟩
    · simp only [shootingCoordinates]; exact abs_sine_lt_one _ _ hv
    · simp only [shootingCoordinates]; linarith
    · simp only [shootingCoordinates]; exact depth_lt_one μ c hμ0 hμ1 hc _
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with h0' | h0'
      · rw [h0', φ.map_zero_apply]; exact hmv
      rcases eq_or_lt_of_le ht.1 with h1' | h1'
      · rw [← h1']; exact moving_of_velocity hv
      refine moving_of_velocity ?_
      have := (birkhoff_near_quadrant_monotone μ c hμ0 hμ1 hc φ hφ _ (-t) (by linarith) h1 h2 h0
        (fun u hu => hq u ⟨by linarith [hu.1], hu.2⟩) (by rw [neg_neg]; exact (hq t ⟨h1', h0'⟩).2)).2
      rwa [neg_neg] at this
  refine ⟨fun l => Γ0 (-l), α, hα1, hα2, ?_, ?_, ?_, ?_, ?_⟩
  · exact hΓ0c.comp continuousOn_neg (fun l hl => ⟨by linarith [hl.2], by linarith [hl.1]⟩)
  · simpa using hΓ0p
  · simpa using hΓ0m
  · intro l hl
    rcases eq_or_lt_of_le hl.1 with h | h
    · subst h; simp only [neg_neg, hΓ0p]; refine ⟨hα1, by linarith [Real.sqrt_nonneg 2], le_refl _, zero_le_one⟩
    rcases eq_or_lt_of_le hl.2 with h' | h'
    · subst h'; simp only [hΓ0m]
      refine ⟨by linarith [Real.sqrt_nonneg 2], hr2, le_refl _, zero_le_one⟩
    obtain ⟨hs, hη, hη1, -⟩ := key l ⟨h, h'⟩
    have := abs_lt.1 hs
    exact ⟨this.1.le, this.2.le, hη.le, hη1.le⟩
  · intro l hl
    obtain ⟨hs, hη, -, rest⟩ := key l hl
    exact ⟨hs, hη, rest⟩

private lemma curve_of_left_limit (F : ℝ → ℝ × ℝ) (b : ℝ) (hb : 0 < b) (hF : ContinuousOn F (Ioo 0 b))
    (L : ℝ × ℝ) (hL : Tendsto F (𝓝[>] 0) (𝓝 L)) :
    ∃ Γ : ℝ → ℝ × ℝ, ContinuousOn Γ (Ico (-1) 1) ∧ Γ (-1) = L ∧
      (∀ l ∈ Ioo (-1 : ℝ) 1, b * (1 + l) / 2 ∈ Ioo 0 b ∧ Γ l = F (b * (1 + l) / 2)) ∧
      (∀ R, Tendsto F (𝓝[<] b) (𝓝 R) → ContinuousOn Γ (Icc (-1) 1) ∧ Γ 1 = R) := by
  set E := extendFrom (Ioo 0 b) F
  refine ⟨fun l => E (b * (1 + l) / 2), ?_, ?_, ?_, ?_⟩
  · apply (continuousOn_Ico_extendFrom_Ioo hF hL).comp (by fun_prop)
    intro l hl
    constructor <;> nlinarith [hl.1, hl.2]
  · simp only; rw [show b * (1 + -1) / 2 = 0 by ring]
    exact eq_lim_at_left_extendFrom_Ioo hb hL
  · intro l hl
    have hm : b * (1 + l) / 2 ∈ Ioo 0 b := by
      constructor <;> nlinarith [hl.1, hl.2]
    exact ⟨hm, extendFrom_extends hF _ hm⟩
  · intro R hR
    refine ⟨?_, ?_⟩
    · apply (continuousOn_Icc_extendFrom_Ioo hF hL hR).comp (by fun_prop)
      intro l hl
      constructor <;> nlinarith [hl.1, hl.2]
    · simp only; rw [show b * (1 + 1) / 2 = b by ring]
      exact eq_lim_at_right_extendFrom_Ioo hb hR

private theorem far_shooting_family_rest (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ Γ : ℝ → ℝ × ℝ,
      Γ (-1) = (-(Real.sqrt 2 / 2), 0) ∧
      (∀ t ∈ Set.Ico (-1 : ℝ) 1,
        -1 ≤ (Γ t).1 ∧ (Γ t).1 ≤ 1 ∧ 0 ≤ (Γ t).2 ∧ (Γ t).2 ≤ 1) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < (Γ t).2 ∧
        ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
          (x : Phase) 0 = 0 ∧ (x : Phase) 3 = 0 ∧ (x : Phase) 1 ≠ 0 ∧
          (∀ u ∈ Set.Ioo 0 τ,
            relativePosition μ ((φ u x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
          StrictMonoOn
            (fun u : ℝ => relativePosition μ ((φ u x : LeftEnergyState μ c) : Phase) 0)
            (Set.Icc 0 τ) ∧
          relativePosition μ ((φ τ x : LeftEnergyState μ c) : Phase) 0 = 0 ∧
          0 < jacobiVelocity
            (leviCivitaToJacobi μ ((φ τ x : LeftEnergyState μ c) : Phase)) 0 ∧
          (∀ u ∈ Set.Icc 0 τ, Moving μ ((φ u x : LeftEnergyState μ c) : Phase)) ∧
          shootingCoordinates μ ((φ τ x : LeftEnergyState μ c) : Phase) = Γ t) ∧
      ((ContinuousOn Γ (Set.Icc (-1) 1) ∧
        ((((Γ 1).1 = -1 ∨ (Γ 1).1 = 1) ∧ 0 < (Γ 1).2) ∨
          ((Γ 1).2 = 0 ∧ Real.sqrt 2 / 2 < (Γ 1).1)) ∧
        -1 ≤ (Γ 1).1 ∧ (Γ 1).1 ≤ 1 ∧ 0 ≤ (Γ 1).2 ∧ (Γ 1).2 ≤ 1) ∨
       (ContinuousOn Γ (Set.Ico (-1) 1) ∧ ∃ d : ℝ, 0 < d ∧
        (∀ s : LeftEnergyState μ c, relativePosition μ (s : Phase) 0 = 0 →
          relativePosition μ (s : Phase) 1 < 0 →
          0 < jacobiVelocity (leviCivitaToJacobi μ (s : Phase)) 0 →
          -relativePosition μ (s : Phase) 1 < d) ∧
        Filter.Tendsto (fun t : ℝ => (Γ t).2) (nhdsWithin 1 (Set.Iio 1)) (nhds d))) := by
  obtain ⟨b, hb, E, S, T, hFc, hL, hEnd, hreal⟩ :=
    far_crossing_curve_rest μ c hμ0 hμ1 hc φ hφ
  obtain ⟨Γ0, hΓ0c, hΓ0m, hΓ0i, hΓ0R⟩ := curve_of_left_limit _ b hb hFc _ hL
  have hr2 : Real.sqrt 2 / 2 ≤ 1 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  set C : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hC
  have hval : ∀ r ∈ Ioo 0 b,
      shootingCoordinates μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase) ∈ C := by
    intro r hr
    obtain ⟨-, -, -, -, -, hend, -, -, -, -⟩ := hreal r hr
    have h1 := abs_le.1 (abs_sine_le_one
      (jacobiVelocity (leviCivitaToJacobi μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase)) 0)
      (jacobiVelocity (leviCivitaToJacobi μ ((φ (T r) (S r) : LeftEnergyState μ c) : Phase)) 1))
    have h2 := depth_lt_one μ c hμ0 hμ1 hc (φ (T r) (S r))
    exact ⟨⟨h1.1, h1.2⟩, ⟨by simp only [shootingCoordinates]; linarith,
      by simp only [shootingCoordinates]; linarith⟩⟩
  refine ⟨Γ0, hΓ0m, ?_, ?_, ?_⟩
  · intro l hl
    rcases eq_or_lt_of_le hl.1 with h | h
    · subst h; rw [hΓ0m]
      exact ⟨by linarith [hr2], by linarith [Real.sqrt_nonneg 2], le_refl _, zero_le_one⟩
    obtain ⟨hm, hv⟩ := hΓ0i l ⟨h, hl.2⟩
    have := hval _ hm
    rw [← hv] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  · intro l hl
    obtain ⟨hm, hv⟩ := hΓ0i l hl
    obtain ⟨h0, h3, h1, hT, hlow, hend, hmono, hx, hvel, hmv⟩ := hreal _ hm
    rw [hv]
    refine ⟨?_, S _, T _, hT, h0, h3, h1, hlow, hmono, hx, hvel, hmv, rfl⟩
    simp only [shootingCoordinates]; linarith
  rcases hEnd with ⟨hE, hR⟩ | ⟨hE2, hEb, hR⟩
  · obtain ⟨hc', hΓ1⟩ := hΓ0R E hR
    have hEC : E ∈ C := by
      have hcl : IsClosed C := isClosed_Icc.prod isClosed_Icc
      exact hcl.mem_of_tendsto hR (Filter.mem_of_superset (Ioo_mem_nhdsLT hb) hval)
    refine Or.inl ⟨hc', by rw [hΓ1]; exact hE, ?_⟩
    rw [hΓ1]; exact ⟨hEC.1.1, hEC.1.2, hEC.2.1, hEC.2.2⟩
  · refine Or.inr ⟨hΓ0c, E.2, hE2, hEb, ?_⟩
    have hmap : Tendsto (fun l : ℝ => b * (1 + l) / 2) (𝓝[<] 1) (𝓝[<] b) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun l : ℝ => b * (1 + l) / 2) (𝓝 1) (𝓝 (b * (1 + 1) / 2)) :=
          (by fun_prop : Continuous fun l : ℝ => b * (1 + l) / 2).tendsto 1
        rw [show b * (1 + 1) / 2 = b by ring] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with l hl
        simp only [mem_Iio] at hl ⊢; nlinarith
    have hcomp := hR.comp hmap
    apply hcomp.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with l hl
    simp only [Function.comp]
    rw [(hΓ0i l hl).2]




-- ===== Solutions.Abstract =====




-- ===== Solutions.CM29 =====
/-! Birkhoff's identity (59): the angular momentum about the primary along far arcs. -/

-- ===== Solutions.CM38 =====
private lemma seg_coords {p q z : ℝ × ℝ} (hz : z ∈ range (Path.segment p q)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ z.1 = p.1 + θ * (q.1 - p.1) ∧ z.2 = p.2 + θ * (q.2 - p.2) := by
  rw [Path.range_segment] at hz
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  refine ⟨v, hv, by linarith, ?_, ?_⟩ <;> simp <;> rw [show u = 1 - v by linarith] <;> ring

/-- A path on `[-1,1]` from a function continuous there. -/
private def toPath (Γ : ℝ → ℝ × ℝ) (hΓ : ContinuousOn Γ (Icc (-1) 1)) : Path (Γ (-1)) (Γ 1) where
  toFun t := Γ (2 * (t : ℝ) - 1)
  continuous_toFun := hΓ.comp_continuous (by fun_prop) (fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
  source' := by simp
  target' := by norm_num

private lemma toPath_range {Γ : ℝ → ℝ × ℝ} {hΓ : ContinuousOn Γ (Icc (-1) 1)} {z : ℝ × ℝ}
    (hz : z ∈ range (toPath Γ hΓ)) : ∃ s ∈ Icc (-1 : ℝ) 1, Γ s = z := by
  obtain ⟨t, rfl⟩ := hz
  exact ⟨2 * (t : ℝ) - 1, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩

private lemma extend_mem_range {x y : ℝ × ℝ} (γ : Path x y) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    γ.extend ((s + 1) / 2) ∈ range γ := by
  rw [← Path.extend_range]; exact mem_range_self _



private lemma jacobiH_velocity_form (μ : ℝ) (J : Phase) :
    jacobiHamiltonian μ J =
      ((J 2 - J 1) ^ 2 + (J 3 + J 0) ^ 2) / 2 - (J 0 ^ 2 + J 1 ^ 2) / 2
        - (1 - μ) / Real.sqrt ((J 0 + μ) ^ 2 + J 1 ^ 2)
        - μ / Real.sqrt ((J 0 - 1 + μ) ^ 2 + J 1 ^ 2) := by
  unfold jacobiHamiltonian; ring

private lemma lc_energy_identity (μ c : ℝ) (y : Phase) (hy : 0 < zNormSq y)
    (hDy : 0 < secondCollisionDistanceSq y) :
    jacobiHamiltonian μ (leviCivitaToJacobi μ y) =
      leviCivitaHamiltonian μ c y / zNormSq y - c := by
  have hr1 : Real.sqrt ((2 * (y 0 ^ 2 - y 1 ^ 2) - μ + μ) ^ 2 + (4 * y 0 * y 1) ^ 2) =
      2 * zNormSq y := by
    rw [show (2 * (y 0 ^ 2 - y 1 ^ 2) - μ + μ) ^ 2 + (4 * y 0 * y 1) ^ 2 =
      (2 * zNormSq y) ^ 2 by unfold zNormSq; ring]
    exact Real.sqrt_sq (by positivity)
  have hr2 : Real.sqrt ((2 * (y 0 ^ 2 - y 1 ^ 2) - μ - 1 + μ) ^ 2 + (4 * y 0 * y 1) ^ 2) =
      Real.sqrt (secondCollisionDistanceSq y) := by
    congr 1; unfold secondCollisionDistanceSq; ring
  have hSpos : 0 < Real.sqrt (secondCollisionDistanceSq y) := Real.sqrt_pos.2 hDy
  simp only [jacobiHamiltonian, leviCivitaToJacobi, leviCivitaPosition, leviCivitaMomentum,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hr1, hr2]
  unfold leviCivitaHamiltonian wNormSq
  have hy' : zNormSq y ≠ 0 := hy.ne'
  unfold zNormSq at hy' ⊢
  field_simp
  ring

/-- Two states on the regular energy level, both on the line `x_rel = 0` below the axis,
with the same shooting coordinates and positive horizontal velocity, agree up to sign. -/
private lemma shooting_match (μ c : ℝ) (A B : Phase)
    (hA : A ∈ regularEnergyLocus μ c) (hB : B ∈ regularEnergyLocus μ c)
    (hA0 : relativePosition μ A 0 = 0) (hB0 : relativePosition μ B 0 = 0)
    (hAy : 0 < (shootingCoordinates μ A).2)
    (hvA : 0 < jacobiVelocity (leviCivitaToJacobi μ A) 0)
    (hvB : 0 < jacobiVelocity (leviCivitaToJacobi μ B) 0)
    (hAB : shootingCoordinates μ A = shootingCoordinates μ B) :
    B = A ∨ B = -A := by
  have e1 := congrArg Prod.fst hAB
  have e2 := congrArg Prod.snd hAB
  simp only [shootingCoordinates] at e1 e2 hAy
  simp only [relativePosition, leviCivitaPosition, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at hA0 hB0 e2 hAy
  -- positions
  have hA1 : A 1 = -A 0 := by
    have h : (A 1 + A 0) * (A 1 - A 0) = 0 := by linear_combination -hA0 / 2
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · have : A 1 = A 0 := by linarith
      rw [this] at hAy; nlinarith [sq_nonneg (A 0)]
  have hB1 : B 1 = -B 0 := by
    have h : (B 1 + B 0) * (B 1 - B 0) = 0 := by linear_combination -hB0 / 2
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · have : B 1 = B 0 := by linarith
      rw [this] at e2; nlinarith [sq_nonneg (B 0)]
  have hAne : A 0 ≠ 0 := by rintro h; rw [h] at hAy; simp at hAy
  have hsq : B 0 ^ 2 = A 0 ^ 2 := by rw [hA1, hB1] at e2; nlinarith
  have hzA : 0 < zNormSq A := by unfold zNormSq; positivity
  have hzB : 0 < zNormSq B := by
    unfold zNormSq; rw [hsq]; positivity
  -- energies
  have hHA := lc_energy_identity μ c A hzA hA.2
  have hHB := lc_energy_identity μ c B hzB hB.2
  rw [hA.1, zero_div] at hHA
  rw [hB.1, zero_div] at hHB
  set JA := leviCivitaToJacobi μ A with hJA
  set JB := leviCivitaToJacobi μ B with hJB
  have q0A : JA 0 = 2 * (A 0 ^ 2 - A 1 ^ 2) - μ := by
    simp [hJA, leviCivitaToJacobi, leviCivitaPosition]
  have q1A : JA 1 = 4 * A 0 * A 1 := by simp [hJA, leviCivitaToJacobi, leviCivitaPosition]
  have q0B : JB 0 = 2 * (B 0 ^ 2 - B 1 ^ 2) - μ := by
    simp [hJB, leviCivitaToJacobi, leviCivitaPosition]
  have q1B : JB 1 = 4 * B 0 * B 1 := by simp [hJB, leviCivitaToJacobi, leviCivitaPosition]
  have hq0 : JB 0 = JA 0 := by rw [q0A, q0B]; linarith
  have hq1 : JB 1 = JA 1 := by rw [q1A, q1B]; linarith
  have hnorm : (JB 2 - JB 1) ^ 2 + (JB 3 + JB 0) ^ 2 = (JA 2 - JA 1) ^ 2 + (JA 3 + JA 0) ^ 2 := by
    rw [jacobiH_velocity_form] at hHA hHB
    rw [hq0, hq1] at hHB
    rw [hq0, hq1]
    linarith
  simp only [jacobiVelocity, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    at e1 hvA hvB
  rw [hnorm] at e1
  have hsqrt : 0 < Real.sqrt ((JA 2 - JA 1) ^ 2 + (JA 3 + JA 0) ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  have hv1 : JB 3 + JB 0 = JA 3 + JA 0 := by
    field_simp at e1; linarith
  have hv0 : JB 2 - JB 1 = JA 2 - JA 1 := by
    rw [hv1] at hnorm
    have : (JB 2 - JB 1) ^ 2 = (JA 2 - JA 1) ^ 2 := by linarith
    nlinarith
  have p0 : JB 2 = JA 2 := by linarith
  have p1 : JB 3 = JA 3 := by linarith
  -- momenta in Levi-Civita coordinates
  have p0A : JA 2 = (A 2 * A 0 - A 3 * A 1) / zNormSq A := by
    simp [hJA, leviCivitaToJacobi, leviCivitaMomentum]
  have p1A : JA 3 = (A 2 * A 1 + A 3 * A 0) / zNormSq A := by
    simp [hJA, leviCivitaToJacobi, leviCivitaMomentum]
  have p0B : JB 2 = (B 2 * B 0 - B 3 * B 1) / zNormSq B := by
    simp [hJB, leviCivitaToJacobi, leviCivitaMomentum]
  have p1B : JB 3 = (B 2 * B 1 + B 3 * B 0) / zNormSq B := by
    simp [hJB, leviCivitaToJacobi, leviCivitaMomentum]
  rw [p0A, p0B] at p0
  rw [p1A, p1B] at p1
  have hzz : zNormSq B = zNormSq A := by unfold zNormSq; rw [hA1, hB1]; linear_combination 2 * hsq
  rw [hzz] at p0 p1
  have hzA' := hzA.ne'
  rw [div_left_inj' hzA', hA1, hB1] at p0 p1
  -- p0 : B2 B0 + B3 B0 = A2 A0 + A3 A0 ; p1 : -B2 B0 + B3 B0 = -A2 A0 + A3 A0
  have s1 : B 0 * (B 2 + B 3) = A 0 * (A 2 + A 3) := by linarith
  have s2 : B 0 * (B 3 - B 2) = A 0 * (A 3 - A 2) := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · left
    have hB0ne : B 0 ≠ 0 := by rw [h]; exact hAne
    have t1 : B 2 + B 3 = A 2 + A 3 := by
      rw [h] at s1; exact mul_left_cancel₀ hAne s1
    have t2 : B 3 - B 2 = A 3 - A 2 := by
      rw [h] at s2; exact mul_left_cancel₀ hAne s2
    funext i; fin_cases i
    · exact h
    · simp [hA1, hB1, h]
    · simp; linarith
    · simp; linarith
  · right
    have t1 : B 2 + B 3 = -(A 2 + A 3) := by
      rw [h] at s1
      have : A 0 * (-(B 2 + B 3)) = A 0 * (A 2 + A 3) := by linarith
      have := mul_left_cancel₀ hAne this; linarith
    have t2 : B 3 - B 2 = -(A 3 - A 2) := by
      rw [h] at s2
      have : A 0 * (-(B 3 - B 2)) = A 0 * (A 3 - A 2) := by linarith
      have := mul_left_cancel₀ hAne this; linarith
    funext i; fin_cases i
    · simpa using h
    · simp [hA1, hB1, h]
    · simp; linarith
    · simp; linarith

private lemma relPos_neg' (μ : ℝ) (s : Phase) : relativePosition μ (-s) = relativePosition μ s := by
  funext i; fin_cases i <;> simp [relativePosition, leviCivitaPosition]

private lemma mem_locus {μ c : ℝ} (x : LeftEnergyState μ c) : (x : Phase) ∈ regularEnergyLocus μ c :=
  connectedComponentIn_subset _ _ x.2

/-- Matching a near and a far crossing state with equal shooting coordinates gives the
symmetric half-orbit. -/
private lemma finish_match (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (xN : LeftEnergyState μ c) (τN : ℝ) (hτN : 0 < τN)
    (hN1 : (xN : Phase) 1 = 0) (hN2 : (xN : Phase) 2 = 0) (hN0 : (xN : Phase) 0 ≠ 0)
    (hNlow : ∀ t ∈ Set.Ioo (-τN) 0,
      relativePosition μ ((φ t xN : LeftEnergyState μ c) : Phase) 1 < 0)
    (hNmono : StrictMonoOn
      (fun t : ℝ => relativePosition μ ((φ t xN : LeftEnergyState μ c) : Phase) 0)
      (Set.Icc (-τN) 0))
    (hNx : relativePosition μ ((φ (-τN) xN : LeftEnergyState μ c) : Phase) 0 = 0)
    (hNv : 0 < jacobiVelocity (leviCivitaToJacobi μ ((φ (-τN) xN : LeftEnergyState μ c) : Phase)) 0)
    (xF : LeftEnergyState μ c) (τF : ℝ) (hτF : 0 < τF)
    (hF0 : (xF : Phase) 0 = 0) (hF3 : (xF : Phase) 3 = 0) (hF1 : (xF : Phase) 1 ≠ 0)
    (hFlow : ∀ u ∈ Set.Ioo 0 τF,
      relativePosition μ ((φ u xF : LeftEnergyState μ c) : Phase) 1 < 0)
    (hFmono : StrictMonoOn
      (fun u : ℝ => relativePosition μ ((φ u xF : LeftEnergyState μ c) : Phase) 0)
      (Set.Icc 0 τF))
    (hFx : relativePosition μ ((φ τF xF : LeftEnergyState μ c) : Phase) 0 = 0)
    (hFv : 0 < jacobiVelocity (leviCivitaToJacobi μ ((φ τF xF : LeftEnergyState μ c) : Phase)) 0)
    (hNm : ∀ t ∈ Set.Icc (-τN) 0, Moving μ ((φ t xN : LeftEnergyState μ c) : Phase))
    (hFm : ∀ u ∈ Set.Icc 0 τF, Moving μ ((φ u xF : LeftEnergyState μ c) : Phase))
    (hη : 0 < (shootingCoordinates μ ((φ (-τN) xN : LeftEnergyState μ c) : Phase)).2)
    (hst : shootingCoordinates μ ((φ (-τN) xN : LeftEnergyState μ c) : Phase) =
      shootingCoordinates μ ((φ τF xF : LeftEnergyState μ c) : Phase)) :
    ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
      (x : Phase) 0 = 0 ∧ (x : Phase) 3 = 0 ∧ (x : Phase) 1 ≠ 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 1 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 2 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 0 ≠ 0 ∧
      (∀ t ∈ Set.Icc 0 τ, Moving μ ((φ t x : LeftEnergyState μ c) : Phase)) ∧
      (∀ t ∈ Set.Ioo 0 τ,
        relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
      StrictMonoOn
        (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0)
        (Set.Icc 0 τ) := by
  have hanti := leviCivita_flow_antipodally_equivariant μ c hμ0 hμ1 hc φ hφ
  -- matching of the two crossing states
  set MN := φ (-τN) xN with hMN
  set MF := φ τF xF with hMF
  have hmatch : (MF : Phase) = (MN : Phase) ∨ (MF : Phase) = -(MN : Phase) := by
    apply shooting_match μ c _ _ (mem_locus MN) (mem_locus MF) hNx hFx
    · exact hη
    · exact hNv
    · exact hFv
    · exact hst
  -- transport along the flow
  have htrans : ∀ u : ℝ, (φ u MF : Phase) = (φ u MN : Phase) ∨
      (φ u MF : Phase) = -(φ u MN : Phase) := by
    intro u
    rcases hmatch with h | h
    · left; rw [Subtype.ext h]
    · right; exact hanti u MN MF h
  have hshift : ∀ u : ℝ, (φ (τF + u) xF : Phase) = (φ (u - τN) xN : Phase) ∨
      (φ (τF + u) xF : Phase) = -(φ (u - τN) xN : Phase) := by
    intro u
    have e1 : φ (τF + u) xF = φ u MF := by
      rw [hMF, ← Flow.map_add, add_comm]
    have e2 : φ (u - τN) xN = φ u MN := by
      rw [hMN, ← Flow.map_add, sub_eq_add_neg]
    rw [e1, e2]; exact htrans u
  have hrel : ∀ u : ℝ, relativePosition μ (φ (τF + u) xF : Phase) =
      relativePosition μ (φ (u - τN) xN : Phase) := by
    intro u
    rcases hshift u with h | h <;> rw [h]; rw [relPos_neg']
  refine ⟨xF, τF + τN, by linarith, hF0, hF3, hF1, ?_⟩
  have hendpt := hshift τN
  rw [sub_self, Flow.map_zero_apply] at hendpt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hendpt with h | h <;> rw [h] <;> simp [hN1]
  · rcases hendpt with h | h <;> rw [h] <;> simp [hN2]
  · rcases hendpt with h | h <;> rw [h] <;> simpa using hN0
  · intro u hu
    rcases le_total u τF with h | h
    · exact hFm u ⟨hu.1, h⟩
    · have h3 := hshift (u - τF)
      rw [show τF + (u - τF) = u by ring] at h3
      have h4 := hNm (u - τF - τN) ⟨by linarith, by linarith [hu.2]⟩
      rcases h3 with h3 | h3 <;> rw [h3]
      · exact h4
      · exact h4.neg
  · intro u hu
    rcases lt_trichotomy u τF with h | h | h
    · exact hFlow u ⟨hu.1, h⟩
    · subst h
      have : (shootingCoordinates μ (MF : Phase)).2 =
          (shootingCoordinates μ (MN : Phase)).2 := by rw [hMF, hMN, hst]
      simp only [shootingCoordinates] at this hη
      rw [hMF] at this
      rw [hMN] at this
      linarith
    · have := hrel (u - τF)
      rw [show τF + (u - τF) = u by ring] at this
      rw [this]
      apply hNlow
      constructor <;> linarith [hu.2]
  · have hA : StrictMonoOn
        (fun t : ℝ => relativePosition μ ((φ t xF : LeftEnergyState μ c) : Phase) 0)
        (Icc (τF) (τF + τN)) := by
      intro a ha b hb hab
      have ea := hrel (a - τF)
      have eb := hrel (b - τF)
      rw [show τF + (a - τF) = a by ring] at ea
      rw [show τF + (b - τF) = b by ring] at eb
      simp only
      rw [ea, eb]
      apply hNmono
      · constructor <;> linarith [ha.1, ha.2]
      · constructor <;> linarith [hb.1, hb.2]
      · linarith
    have := StrictMonoOn.union hFmono hA
      (isGreatest_Icc hτF.le) (isLeast_Icc (by linarith))
    rwa [Icc_union_Icc_eq_Icc hτF.le (by linarith)] at this

private theorem shooting_rest (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
      (x : Phase) 0 = 0 ∧ (x : Phase) 3 = 0 ∧ (x : Phase) 1 ≠ 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 1 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 2 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 0 ≠ 0 ∧
      (∀ t ∈ Set.Icc 0 τ, Moving μ ((φ t x : LeftEnergyState μ c) : Phase)) ∧
      (∀ t ∈ Set.Ioo 0 τ,
        relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
      StrictMonoOn
        (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0)
        (Set.Icc 0 τ) := by
  obtain ⟨Γ, α, hα1, hα2, hΓc, hΓ0, hΓ1, hΓR, hΓi⟩ :=
    near_family μ c hμ0 hμ1 hc φ hφ
  obtain ⟨Γ', hΓ'0, hΓ'R, hΓ'i, hcase⟩ := far_shooting_family_rest μ c hμ0 hμ1 hc φ hφ
  have hr2 : 0 < Real.sqrt 2 / 2 := by positivity
  have hr2' : Real.sqrt 2 / 2 ≤ 1 := by
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  -- conclusion from an interior intersection
  have hfin : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, Γ s = Γ' t → ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
          (x : Phase) 0 = 0 ∧ (x : Phase) 3 = 0 ∧ (x : Phase) 1 ≠ 0 ∧
          ((φ τ x : LeftEnergyState μ c) : Phase) 1 = 0 ∧
          ((φ τ x : LeftEnergyState μ c) : Phase) 2 = 0 ∧
          ((φ τ x : LeftEnergyState μ c) : Phase) 0 ≠ 0 ∧
          (∀ t ∈ Set.Icc 0 τ, Moving μ ((φ t x : LeftEnergyState μ c) : Phase)) ∧
      (∀ t ∈ Set.Ioo 0 τ,
            relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
          StrictMonoOn
            (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0)
            (Set.Icc 0 τ) := by
    intro s hsi t hti hst
    obtain ⟨hσ, hη, xN, τN, hτN, hN1, hN2, hN0, hNlow, hNmono, hNx, hNv, hNm, hNc⟩ := hΓi s hsi
    obtain ⟨_, xF, τF, hτF, hF0, hF3, hF1, hFlow, hFmono, hFx, hFv, hFm, hFc⟩ := hΓ'i t hti
    exact finish_match μ c hμ0 hμ1 hc φ hφ xN τN hτN hN1 hN2 hN0 hNlow hNmono hNx hNv
      xF τF hτF hF0 hF3 hF1 hFlow hFmono hFx hFv hNm hFm (by rw [hNc]; exact hη)
      (by rw [hNc, hFc, hst])
  -- near endpoints are not hit at positive depth or at the far start
  have hsi_of : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Ico (-1 : ℝ) 1, Γ s = Γ' t →
      s ∈ Ioo (-1 : ℝ) 1 ∧ t ∈ Ioo (-1 : ℝ) 1 := by
    intro s hs t ht hst
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩
      rintro rfl
      rw [hΓ'0] at hst
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h; rw [hΓ0] at hst; have := congrArg Prod.fst hst; simp at this; linarith
      rcases eq_or_lt_of_le hs.2 with h' | h'
      · subst h'; rw [hΓ1] at hst; have := congrArg Prod.fst hst; simp at this; linarith
      have := (hΓi s ⟨h, h'⟩).2.1; rw [hst] at this; simp at this
    refine ⟨⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, ht'⟩
    · rintro rfl
      have := (hΓ'i t ht').1; rw [← hst, hΓ0] at this; simp at this
    · rintro rfl
      have := (hΓ'i t ht').1; rw [← hst, hΓ1] at this; simp at this
  rcases hcase with ⟨hΓ'c, hΓ'end, hΓ'1R⟩ | ⟨hΓ'c, d, hd, hdB, hdT⟩
  · -- the far family reaches a side or the axis
    have hΓ'R' : ∀ t ∈ Icc (-1 : ℝ) 1,
        -1 ≤ (Γ' t).1 ∧ (Γ' t).1 ≤ 1 ∧ 0 ≤ (Γ' t).2 ∧ (Γ' t).2 ≤ 1 := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h]; exact hΓ'1R
      · exact hΓ'R t ⟨ht.1, h⟩
    have hend : (Γ' 1).1 = -1 ∨ (Γ' 1).1 = 1 ∨
        ((Γ' 1).2 = 0 ∧ ((Γ' 1).1 < α ∨ Real.sqrt 2 / 2 < (Γ' 1).1)) := by
      rcases hΓ'end with ⟨h | h, _⟩ | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h1, Or.inr h2⟩)
    obtain ⟨s, hs, t, ht, hst⟩ := PlanarTopology.interlaced_arcs_in_rectangle Γ Γ' (-1) 1 1 α
      (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) (by norm_num) one_pos (by linarith) hα1 hr2'
      hα2 (by linarith) hΓc hΓ'c hΓR hΓ'R' hΓ0 hΓ1 hΓ'0 hend
    rcases eq_or_lt_of_le ht.2 with h | h
    · exfalso; subst h
      rcases eq_or_lt_of_le hs.1 with h1 | h1
      · subst h1; rw [hΓ0] at hst
        rcases hΓ'end with ⟨_, h3⟩ | ⟨_, h3⟩
        · rw [← hst] at h3; simp at h3
        · rw [← hst] at h3; simp at h3; linarith
      rcases eq_or_lt_of_le hs.2 with h1' | h1'
      · subst h1'; rw [hΓ1] at hst
        rcases hΓ'end with ⟨_, h3⟩ | ⟨_, h3⟩
        · rw [← hst] at h3; simp at h3
        · rw [← hst] at h3; simp at h3
      have hσ := (hΓi s ⟨h1, h1'⟩).1
      rcases hΓ'end with ⟨h2 | h2, _⟩ | ⟨h2, _⟩
      · rw [← hst] at h2; rw [h2] at hσ; simp at hσ
      · rw [← hst] at h2; rw [h2] at hσ; simp at hσ
      · have := (hΓi s ⟨h1, h1'⟩).2.1; rw [hst, h2] at this; simp at this
    obtain ⟨hsi, hti⟩ := hsi_of s hs t ⟨ht.1, h⟩ hst
    exact hfin s hsi t hti hst
  · -- the far family ends at a state of rest: truncate below the rest depth
    have hΓd : ∀ s ∈ Icc (-1 : ℝ) 1, (Γ s).2 < d := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h; rw [hΓ0]; exact hd
      rcases eq_or_lt_of_le hs.2 with h' | h'
      · subst h'; rw [hΓ1]; exact hd
      obtain ⟨-, hη, xN, τN, -, -, -, -, -, -, hNx, hNv, -, hNc⟩ := hΓi s ⟨h, h'⟩
      rw [← hNc] at hη ⊢
      simp only [shootingCoordinates] at hη ⊢
      exact hdB _ hNx (by linarith) hNv
    obtain ⟨sm, hsm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num : (-1:ℝ) ≤ 1))
      (continuous_snd.comp_continuousOn hΓc)
    set m := (Γ sm).2 with hm
    have hmd : m < d := hΓd sm hsm
    have hm0 : 0 ≤ m := by
      have := hmax (show (-1:ℝ) ∈ Icc (-1) 1 from ⟨le_rfl, by norm_num⟩)
      simp only [mem_setOf_eq, Function.comp] at this; rw [hΓ0] at this; exact this
    have hΓm : ∀ s ∈ Icc (-1 : ℝ) 1, (Γ s).2 ≤ m := fun s hs => hmax hs
    set h := (m + d) / 2 with hh
    have hmh : m < h := by linarith
    have hhd : h < d := by linarith
    have hh0 : 0 < h := by linarith
    obtain ⟨t0, ht0, ht0h⟩ : ∃ t0 ∈ Ioo (-1 : ℝ) 1, h < (Γ' t0).2 := by
      have h1 : ∀ᶠ t in 𝓝[<] (1:ℝ), h < (Γ' t).2 := hdT (Ioi_mem_nhds hhd)
      have h2 : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (-1 : ℝ) 1 :=
        Ioo_mem_nhdsLT (by norm_num)
      obtain ⟨t, ht1, ht2⟩ := (h2.and h1).exists
      exact ⟨t, ht1, ht2⟩
    set u : ℝ → ℝ := fun t => -1 + (t + 1) * (t0 + 1) / 2 with hu
    have huI : ∀ t ∈ Icc (-1 : ℝ) 1, u t ∈ Ico (-1 : ℝ) 1 := by
      intro t ht
      simp only [hu]
      constructor
      · nlinarith [ht.1, ht0.1]
      · nlinarith [ht.2, ht0.2, ht.1, ht0.1]
    set Γc : ℝ → ℝ × ℝ := fun t => ((Γ' (u t)).1, min (Γ' (u t)).2 h) with hΓcdef
    have hG : ContinuousOn (fun t => Γ' (u t)) (Icc (-1) 1) :=
      hΓ'c.comp (by fun_prop : Continuous u).continuousOn huI
    have hmin : ContinuousOn (fun t => min (Γ' (u t)).2 h) (Icc (-1) 1) :=
      continuous_min.comp_continuousOn
        ((continuous_snd.comp_continuousOn hG).prodMk continuousOn_const)
    have hΓcc : ContinuousOn Γc (Icc (-1) 1) :=
      (continuous_fst.comp_continuousOn hG).prodMk hmin
    have hu0 : u (-1) = -1 := by simp only [hu]; ring
    have hu1 : u 1 = t0 := by simp only [hu]; ring
    have hΓc0 : Γc (-1) = (-(Real.sqrt 2 / 2), 0) := by
      simp only [hΓcdef]; rw [hu0, hΓ'0]; simp [hh0.le]
    have hΓc1 : Γc 1 = ((Γ' t0).1, h) := by
      simp only [hΓcdef]; rw [hu1, min_eq_right ht0h.le]
    have hΓcR : ∀ t ∈ Icc (-1 : ℝ) 1, -1 ≤ (Γc t).1 ∧ (Γc t).1 ≤ 1 ∧ 0 ≤ (Γc t).2 ∧ (Γc t).2 ≤ h := by
      intro t ht
      have := hΓ'R (u t) (huI t ht)
      simp only [hΓcdef]
      exact ⟨this.1, this.2.1, le_min this.2.2.1 hh0.le, min_le_right _ _⟩
    set P : Path (Γc (-1)) ((-1 : ℝ), h) :=
      (toPath Γc hΓcc).trans (Path.segment (Γc 1) ((-1 : ℝ), h)) with hP
    set Γ3 : ℝ → ℝ × ℝ := fun t => P.extend ((t + 1) / 2) with hΓ3
    have hΓ3c : ContinuousOn Γ3 (Icc (-1) 1) :=
      (P.continuous_extend.comp (by fun_prop : Continuous fun t : ℝ => (t + 1) / 2)).continuousOn
    have hΓ30 : Γ3 (-1) = (-(Real.sqrt 2 / 2), 0) := by
      simp only [hΓ3]; rw [show ((-1:ℝ) + 1) / 2 = 0 by norm_num, Path.extend_zero]; exact hΓc0
    have hΓ31 : Γ3 1 = ((-1 : ℝ), h) := by
      simp only [hΓ3]; rw [show ((1:ℝ) + 1) / 2 = 1 by norm_num, Path.extend_one]
    have hseg : ∀ z ∈ range (Path.segment (Γc 1) ((-1 : ℝ), h)),
        -1 ≤ z.1 ∧ z.1 ≤ 1 ∧ z.2 = h := by
      intro z hz
      obtain ⟨θ, h0, h1, e1, e2⟩ := seg_coords hz
      have hR1 := hΓcR 1 ⟨by norm_num, le_rfl⟩
      have hp2 : (Γc 1).2 = h := by rw [hΓc1]
      rw [hp2] at e2
      simp only at e1 e2
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; nlinarith [hR1.1, hR1.2.1]
      · rw [e1]; nlinarith [hR1.1, hR1.2.1]
      · rw [e2]; ring
    -- every point of the closed curve comes from the truncated far curve or lies at depth `h`
    have hrange : ∀ t ∈ Icc (-1 : ℝ) 1, (∃ t' ∈ Icc (-1 : ℝ) 1, Γc t' = Γ3 t) ∨
        (-1 ≤ (Γ3 t).1 ∧ (Γ3 t).1 ≤ 1 ∧ (Γ3 t).2 = h) := by
      intro t ht
      have hmem := extend_mem_range P ht
      simp only [hP, Path.trans_range, mem_union] at hmem
      rcases hmem with hz | hz
      · left; exact toPath_range hz
      · right; exact hseg _ hz
    have hΓ3R : ∀ t ∈ Icc (-1 : ℝ) 1,
        -1 ≤ (Γ3 t).1 ∧ (Γ3 t).1 ≤ 1 ∧ 0 ≤ (Γ3 t).2 ∧ (Γ3 t).2 ≤ h := by
      intro t ht
      rcases hrange t ht with ⟨t', ht', he⟩ | ⟨h1, h2, h3⟩
      · rw [← he]; exact hΓcR t' ht'
      · exact ⟨h1, h2, by rw [h3]; exact hh0.le, by rw [h3]⟩
    have hΓRh : ∀ s ∈ Icc (-1 : ℝ) 1,
        -1 ≤ (Γ s).1 ∧ (Γ s).1 ≤ 1 ∧ 0 ≤ (Γ s).2 ∧ (Γ s).2 ≤ h := by
      intro s hs
      have := hΓR s hs
      exact ⟨this.1, this.2.1, this.2.2.1, by linarith [hΓm s hs]⟩
    obtain ⟨s, hs, t, ht, hst⟩ := PlanarTopology.interlaced_arcs_in_rectangle Γ Γ3 (-1) 1 h α
      (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) (by norm_num) hh0 (by linarith) hα1 hr2'
      hα2 (by linarith) hΓc hΓ3c hΓRh hΓ3R hΓ0 hΓ1 hΓ30 (Or.inl (by rw [hΓ31]))
    rcases hrange t ht with ⟨t', ht', he⟩ | ⟨-, -, h3⟩
    · rw [← he] at hst
      have hsd : (Γ s).2 < h := lt_of_le_of_lt (hΓm s hs) hmh
      have hmin : min (Γ' (u t')).2 h = (Γ' (u t')).2 := by
        apply min_eq_left
        by_contra hc'
        push Not at hc'
        have : (Γ s).2 = h := by rw [hst]; simp only [hΓcdef]; exact min_eq_right hc'.le
        linarith
      have hst' : Γ s = Γ' (u t') := by
        rw [hst]; simp only [hΓcdef]; rw [hmin]
      obtain ⟨hsi, hti⟩ := hsi_of s hs (u t') (huI t' ht') hst'
      exact hfin s hsi (u t') hti hst'
    · exfalso
      have : (Γ s).2 = h := by rw [hst, h3]
      linarith [hΓm s hs]


private theorem half_orbit_aux (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
      (x : Phase) 0 = 0 ∧ (x : Phase) 3 = 0 ∧ (x : Phase) 1 ≠ 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 1 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 2 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 0 ≠ 0 ∧
      (∀ t ∈ Set.Ioo 0 τ,
        relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
      StrictMonoOn
        (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0)
        (Set.Icc 0 τ) ∧
      ∀ t ∈ Set.Icc 0 τ,
        ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c)
              ((φ t x : LeftEnergyState μ c) : Phase) 0 = 0 ∧
            hamiltonianVectorField (leviCivitaHamiltonian μ c)
              ((φ t x : LeftEnergyState μ c) : Phase) 1 = 0) := by
  obtain ⟨x, τ, h0, h1, h2, h3, h4, h5, h6, hm, h7, h8⟩ := shooting_rest μ c hμ0 hμ1 hc φ hφ
  refine ⟨x, τ, h0, h1, h2, h3, h4, h5, h6, h7, h8, fun t ht h => hm t ht ?_⟩
  rw [K_hvf μ c _ (mem_locus' (φ t x)).2] at h
  simpa using h

end T116H

end BirkhoffGlobalSection

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
      (x : Phase) 0 = 0 ∧ (x : Phase) 3 = 0 ∧ (x : Phase) 1 ≠ 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 1 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 2 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 0 ≠ 0 ∧
      (∀ t ∈ Set.Ioo 0 τ,
        relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
      StrictMonoOn
        (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0)
        (Set.Icc 0 τ) ∧
      ∀ t ∈ Set.Icc 0 τ,
        ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c)
              ((φ t x : LeftEnergyState μ c) : Phase) 0 = 0 ∧
            hamiltonianVectorField (leviCivitaHamiltonian μ c)
              ((φ t x : LeftEnergyState μ c) : Phase) 1 = 0) :=
  T116H.half_orbit_aux μ c hμ0 hμ1 hc φ hφ

end

namespace BirkhoffGlobalSection

/-- Birkhoff's symmetric half orbit, without rest points. Below the first critical value there is a
trajectory on the selected component which starts perpendicularly on the far half-axis, ends
perpendicularly on the near half-axis, stays strictly below the axis in between, moves strictly
monotonically in the horizontal direction, and whose position velocity never vanishes, the two
endpoints included. -/
theorem birkhoff_shooting_half_orbit_no_rest (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ x : LeftEnergyState μ c, ∃ τ : ℝ, 0 < τ ∧
      (x : Phase) 0 = 0 ∧ (x : Phase) 3 = 0 ∧ (x : Phase) 1 ≠ 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 1 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 2 = 0 ∧
      ((φ τ x : LeftEnergyState μ c) : Phase) 0 ≠ 0 ∧
      (∀ t ∈ Set.Ioo 0 τ,
        relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 1 < 0) ∧
      StrictMonoOn
        (fun t : ℝ => relativePosition μ ((φ t x : LeftEnergyState μ c) : Phase) 0)
        (Set.Icc 0 τ) ∧
      ∀ t ∈ Set.Icc 0 τ,
        ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c)
              ((φ t x : LeftEnergyState μ c) : Phase) 0 = 0 ∧
            hamiltonianVectorField (leviCivitaHamiltonian μ c)
              ((φ t x : LeftEnergyState μ c) : Phase) 1 = 0) := by
  first
  | exact _root_.solution μ c hμ0 hμ1 hc φ hφ
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
