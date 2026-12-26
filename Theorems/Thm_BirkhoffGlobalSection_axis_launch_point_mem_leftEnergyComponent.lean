import Definitions.Def_BirkhoffGlobalSection
import Mathlib.Topology.Connected.PathConnected

section




namespace BirkhoffGlobalSection

/-- The explicit curve of launch points on the axis `z₁ = 0`, `w₂ = 0` lies on the selected
Levi-Civita component as long as its discriminant is positive. -/
private theorem axis_launch_point_mem_leftEnergyComponent_aux (μ c a : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hdisc : ∀ s : ℝ, |s| ≤ |a| →
      0 < (2 * s ^ 3 + μ * s) ^ 2 - 2 * c * s ^ 2 + (1 - μ) + 2 * μ * s ^ 2 / (2 * s ^ 2 + 1)) :
    (![0, a, 2 * a ^ 3 + μ * a + Real.sqrt ((2 * a ^ 3 + μ * a) ^ 2 - 2 * c * a ^ 2 + (1 - μ)
      + 2 * μ * a ^ 2 / (2 * a ^ 2 + 1)), 0] : Phase) ∈ leftEnergyComponent μ c := by
  let d : ℝ → ℝ := fun s => (2 * s ^ 3 + μ * s) ^ 2 - 2 * c * s ^ 2 + (1 - μ)
    + 2 * μ * s ^ 2 / (2 * s ^ 2 + 1)
  let f : ℝ → Phase := fun s => ![0, s, 2 * s ^ 3 + μ * s + Real.sqrt (d s), 0]
  have hd : Continuous d := by
    refine Continuous.add (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun s => ?_)
    positivity
  have hf : Continuous f := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact (by fun_prop : Continuous fun s : ℝ => 2 * s ^ 3 + μ * s).add hd.sqrt
    · exact continuous_const
  have hpre : IsPreconnected (f '' Set.Icc (-|a|) |a|) :=
    isPreconnected_Icc.image f hf.continuousOn
  have h0 : f 0 = leftCollisionPoint μ := by
    ext i; fin_cases i <;> simp [f, d, leftCollisionPoint]
  have hsub : f '' Set.Icc (-|a|) |a| ⊆ regularEnergyLocus μ c := by
    rintro _ ⟨s, hs, rfl⟩
    have hs' := hdisc s (abs_le.2 hs)
    have hD : secondCollisionDistanceSq (f s) = (2 * s ^ 2 + 1) ^ 2 := by
      simp [secondCollisionDistanceSq, f]; ring
    have hp : (0 : ℝ) < 2 * s ^ 2 + 1 := by positivity
    refine ⟨?_, by rw [hD]; positivity⟩
    have hsq := Real.sq_sqrt (show 0 ≤ d s from hs'.le)
    unfold leviCivitaHamiltonian
    rw [hD, Real.sqrt_sq hp.le]
    simp only [f, wNormSq, zNormSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd' : d s = (2 * s ^ 3 + μ * s) ^ 2 - 2 * c * s ^ 2 + (1 - μ)
        + 2 * μ * s ^ 2 / (2 * s ^ 2 + 1) := rfl
    rw [hd'] at hsq ⊢
    set q := Real.sqrt ((2 * s ^ 3 + μ * s) ^ 2 - 2 * c * s ^ 2 + (1 - μ)
        + 2 * μ * s ^ 2 / (2 * s ^ 2 + 1)) with hq
    have : 2 * μ * s ^ 2 / (2 * s ^ 2 + 1) = 2 * (μ * s ^ 2 / (2 * s ^ 2 + 1)) := by ring
    rw [this] at hsq
    have h3 : μ * (0 ^ 2 + s ^ 2) / (2 * s ^ 2 + 1) = μ * s ^ 2 / (2 * s ^ 2 + 1) := by ring
    rw [h3]
    linear_combination hsq / 2
  have hm := hpre.subset_connectedComponentIn (x := leftCollisionPoint μ)
    ⟨0, ⟨by simp, by simp⟩, h0⟩ hsub
  exact hm ⟨a, ⟨neg_abs_le a, le_abs_self a⟩, rfl⟩

end BirkhoffGlobalSection

open BirkhoffGlobalSection

private theorem solution (μ c a : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hdisc : ∀ s : ℝ, |s| ≤ |a| →
      0 < (2 * s ^ 3 + μ * s) ^ 2 - 2 * c * s ^ 2 + (1 - μ) + 2 * μ * s ^ 2 / (2 * s ^ 2 + 1)) :
    (![0, a, 2 * a ^ 3 + μ * a + Real.sqrt ((2 * a ^ 3 + μ * a) ^ 2 - 2 * c * a ^ 2 + (1 - μ)
      + 2 * μ * a ^ 2 / (2 * a ^ 2 + 1)), 0] : Phase) ∈ leftEnergyComponent μ c :=
  axis_launch_point_mem_leftEnergyComponent_aux μ c a hμ0 hμ1 hdisc

end

namespace BirkhoffGlobalSection

/-- The point `(0, a, w₁, 0)` with `w₁` the larger root of the energy equation lies on the selected Levi-Civita component, provided the discriminant is positive for all `|s| ≤ |a|`. -/
theorem axis_launch_point_mem_leftEnergyComponent (μ c a : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hdisc : ∀ s : ℝ, |s| ≤ |a| →
      0 < (2 * s ^ 3 + μ * s) ^ 2 - 2 * c * s ^ 2 + (1 - μ) + 2 * μ * s ^ 2 / (2 * s ^ 2 + 1)) :
    (![0, a, 2 * a ^ 3 + μ * a + Real.sqrt ((2 * a ^ 3 + μ * a) ^ 2 - 2 * c * a ^ 2 + (1 - μ)
      + 2 * μ * a ^ 2 / (2 * a ^ 2 + 1)), 0] : Phase) ∈ leftEnergyComponent μ c := by
  first
  | exact _root_.solution μ c a hμ0 hμ1 hdisc
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
