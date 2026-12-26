import Mathlib.Topology.Instances.Real.Lemmas
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib

section




namespace HryniewiczCriterion

private theorem exists_continuous_polar_lift_aux (z : ℝ → Fin 2 → ℝ) (hz : Continuous z) (h0 : ∀ t, z t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, ∃ ρ : ℝ, 0 < ρ ∧ z t = ρ • rotationVector (θ t) := by
  let f : C(ℝ, ℂ) := ⟨fun t => (z t 0 : ℂ) + (z t 1 : ℂ) * Complex.I, by
    have h0 : Continuous fun t => z t 0 := (continuous_apply 0).comp hz
    have h1 : Continuous fun t => z t 1 := (continuous_apply 1).comp hz
    exact (Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)⟩
  have hf : ∀ t, f t ∈ ({0}ᶜ : Set ℂ) := by
    intro t ht
    apply h0 t
    have ht' : (z t 0 : ℂ) + (z t 1 : ℂ) * Complex.I = 0 := ht
    have hre := congrArg Complex.re ht'
    have him := congrArg Complex.im ht'
    simp at hre him
    ext i; fin_cases i
    · exact hre
    · exact him
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (a₀ := 0) (e₀ := Complex.log (f 0)) (Complex.exp_log (hf 0)) hf
  refine ⟨fun t => (F t).im, Complex.continuous_im.comp F.continuous, fun t =>
    ⟨Real.exp (F t).re, Real.exp_pos _, ?_⟩⟩
  have h1 : Complex.exp (F t) = (z t 0 : ℂ) + (z t 1 : ℂ) * Complex.I := congrFun hF t
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  rw [Complex.exp_re] at hre
  rw [Complex.exp_im] at him
  simp at hre him
  ext i; fin_cases i
  · simp [rotationVector, hre]
  · simp [rotationVector, him]

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (z : ℝ → Fin 2 → ℝ) (hz : Continuous z) (h0 : ∀ t, z t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, ∃ ρ : ℝ, 0 < ρ ∧ z t = ρ • rotationVector (θ t) :=
  exists_continuous_polar_lift_aux z hz h0

end

namespace HryniewiczCriterion

/-- A continuous curve `z : ℝ → ℝ² \ {0}` has a continuous polar angle: `z t = ρ (cos θ(t), sin θ(t))` with
`ρ > 0` depending on `t` and `θ` continuous on all of `ℝ`. -/
theorem exists_continuous_polar_lift (z : ℝ → Fin 2 → ℝ) (hz : Continuous z) (h0 : ∀ t, z t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, ∃ ρ : ℝ, 0 < ρ ∧ z t = ρ • rotationVector (θ t) := by
  first
  | exact _root_.solution z hz h0
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
