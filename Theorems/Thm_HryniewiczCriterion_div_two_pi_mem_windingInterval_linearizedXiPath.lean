import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_isSymplecticPath
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_mulVec_xiCoords
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

section


open HryniewiczCriterion
open scoped ContDiff

namespace HryniewiczCriterion

private theorem div_two_pi_mem_windingInterval_aux (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (w : R4) (hw : fderiv ℝ H (P.x 0) w = 0) (θ ρ : ℝ → ℝ)
    (hθ : ContinuousOn θ (Set.Icc 0 1)) (hρ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ τ) (hρ0 : ρ 0 ≠ 0)
    (hcoord : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      xiCoords H (P.x (P.T * τ)) (reebProjection H (P.x (P.T * τ)) (Y (P.T * τ) w)) =
        ρ τ • rotationVector (θ τ)) :
    (θ 1 - θ 0) / (2 * Real.pi) ∈ windingInterval (linearizedXiPath H P Y) := by
  have hpi := Real.two_pi_pos
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hρ0' : 0 < ρ 0 := lt_of_le_of_ne (hρ 0 h0m) (Ne.symm hρ0)
  obtain ⟨-, hdet, -⟩ := linearizedXiPath_isSymplecticPath H hS P Y hY
  have hc0 : xiCoords H (P.x 0) (reebProjection H (P.x 0) w) = ρ 0 • rotationVector (θ 0) := by
    have := hcoord 0 h0m
    rw [mul_zero, hY.1] at this
    simpa using this
  have hrot : ∀ (k : ℤ) (s : ℝ), rotationVector (s - k * (2 * Real.pi)) = rotationVector s := by
    intro k s
    simp [rotationVector, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have hrv : ∀ s, rotationVector s ≠ 0 := by
    intro s h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [rotationVector] at h0 h1
    have := Real.sin_sq_add_cos_sq s
    rw [h0, h1] at this; norm_num at this
  set k : ℤ := ⌊θ 0 / (2 * Real.pi)⌋
  have hk1 : (k : ℝ) * (2 * Real.pi) ≤ θ 0 := by
    have := Int.floor_le (θ 0 / (2 * Real.pi)); rwa [le_div_iff₀ hpi] at this
  have hk2 : θ 0 < (k + 1 : ℝ) * (2 * Real.pi) := by
    have := Int.lt_floor_add_one (θ 0 / (2 * Real.pi)); rwa [div_lt_iff₀ hpi] at this
  refine ⟨θ 0 - k * (2 * Real.pi), ⟨by linarith, by linarith⟩, fun τ => θ τ - k * (2 * Real.pi),
    ⟨hθ.sub continuousOn_const, rfl, ?_⟩, by ring⟩
  intro τ hτ
  have hmv : (linearizedXiPath H P Y τ).mulVec (rotationVector (θ 0)) =
      (ρ τ / ρ 0) • rotationVector (θ τ) := by
    have h := linearizedXiPath_mulVec_xiCoords H hS P Y hY w hw τ
    rw [hc0, hcoord τ hτ, Matrix.mulVec_smul] at h
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hρ0, one_smul]
  refine ⟨ρ τ / ρ 0, ?_, by rw [hrot, hrot, hmv]⟩
  refine lt_of_le_of_ne (div_nonneg (hρ τ hτ) hρ0'.le) fun h => hrv (θ 0) ?_
  rw [← h, zero_smul] at hmv
  exact Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet τ hτ]; exact one_ne_zero) hmv

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (w : R4) (hw : fderiv ℝ H (P.x 0) w = 0) (θ ρ : ℝ → ℝ)
    (hθ : ContinuousOn θ (Set.Icc 0 1)) (hρ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ τ) (hρ0 : ρ 0 ≠ 0)
    (hcoord : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      xiCoords H (P.x (P.T * τ)) (reebProjection H (P.x (P.T * τ)) (Y (P.T * τ) w)) =
        ρ τ • rotationVector (θ τ)) :
    (θ 1 - θ 0) / (2 * Real.pi) ∈ windingInterval (linearizedXiPath H P Y) :=
  HryniewiczCriterion.div_two_pi_mem_windingInterval_aux H hS P Y hY w hw θ ρ hθ hρ hρ0 hcoord

end

open HryniewiczCriterion
open scoped ContDiff

/-- Rotation of a single solution of the linearized equation. Let `Y` be the linearized flow along a
periodic orbit `P = (x, T)` on a strictly star-shaped level, let `w` be tangent to the level at
`x(0)`, and suppose that the `ξ`-coordinates of `Y(Tτ) w` in the frame `Z₁, Z₂` are
`ρ(τ) (cos θ(τ), sin θ(τ))` for `τ ∈ [0, 1]`, with `θ` continuous, `ρ ≥ 0` and `ρ(0) ≠ 0`. Then
`(θ(1) - θ(0)) / 2π` belongs to the winding interval of the linearized flow on `ξ`. -/
theorem HryniewiczCriterion.div_two_pi_mem_windingInterval_linearizedXiPath (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (w : R4) (hw : fderiv ℝ H (P.x 0) w = 0) (θ ρ : ℝ → ℝ)
    (hθ : ContinuousOn θ (Set.Icc 0 1)) (hρ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ τ) (hρ0 : ρ 0 ≠ 0)
    (hcoord : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      xiCoords H (P.x (P.T * τ)) (reebProjection H (P.x (P.T * τ)) (Y (P.T * τ) w)) =
        ρ τ • rotationVector (θ τ)) :
    (θ 1 - θ 0) / (2 * Real.pi) ∈ windingInterval (linearizedXiPath H P Y) := by
  first
  | exact _root_.solution H hS P Y hY w hw θ ρ hθ hρ hρ0 hcoord
  | (apply _root_.solution <;> assumption)
