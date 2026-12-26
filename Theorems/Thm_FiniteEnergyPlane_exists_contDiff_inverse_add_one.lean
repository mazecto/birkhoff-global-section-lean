import Mathlib
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Definitions.Def_HryniewiczCriterion_GlobalSection

section




namespace FiniteEnergyPlane

section TNBE1

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

open HryniewiczCriterion (R4 Plane hamiltonianVectorField)

/-- The smooth inverse of an increasing lift of a circle map. -/
private theorem tnb_inverse (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ s, 0 < deriv ψ s)
    (hp : ∀ s, ψ (s + 1) = ψ s + 1) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, ψ (χ t) = t) ∧ (∀ s, χ (ψ s) = s) ∧
      ∀ t, χ (t + 1) = χ t + 1 := by
  have hm : StrictMono ψ := strictMono_of_deriv_pos hd
  have hper : Function.Periodic (fun s => ψ s - s) 1 := fun s => by simp only [hp]; ring
  have hint : ∀ n : ℤ, ψ n = ψ 0 + n := fun n => by
    have := hper.int_mul n 0
    simp only [mul_one, zero_add, sub_zero] at this
    linarith
  have hsurj : Function.Surjective ψ := by
    intro t
    have h1 := Int.floor_le (t - ψ 0)
    have h2 := Int.lt_floor_add_one (t - ψ 0)
    set n := ⌊t - ψ 0⌋
    have h3 := hp n
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (n : ℝ) ≤ n + 1 by linarith)
      hψ.continuous.continuousOn (show t ∈ Set.Icc (ψ n) (ψ (n + 1)) by
        rw [h3, hint n]; constructor <;> linarith)
    exact ⟨s, hs⟩
  let E := (hm.orderIsoOfSurjective ψ hsurj).toHomeomorph
  have hE : ∀ s, E s = ψ s := fun s => rfl
  have h1 : ∀ t, ψ (E.symm t) = t := fun t => E.apply_symm_apply t
  have h2 : ∀ s, E.symm (ψ s) = s := fun s => E.symm_apply_apply s
  refine ⟨E.symm, contDiff_iff_contDiffAt.2 fun t => ?_, h1, h2, fun t => ?_⟩
  · exact E.toOpenPartialHomeomorph.contDiffAt_symm_deriv (f₀' := deriv ψ (E.symm t))
      (hd _).ne' (by simp) ((hψ.differentiable (by simp) _).hasDerivAt) hψ.contDiffAt
  · apply hm.injective
    rw [h1, hp, h1]


end TNBE1

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ s, 0 < deriv ψ s)
    (hp : ∀ s, ψ (s + 1) = ψ s + 1) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, ψ (χ t) = t) ∧ (∀ s, χ (ψ s) = s) ∧
      ∀ t, χ (t + 1) = χ t + 1 :=
  tnb_inverse ψ hψ hd hp

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A smooth map `ψ` of the line with `ψ' > 0` and `ψ(s + 1) = ψ(s) + 1` has a smooth inverse with the same
periodicity. -/
theorem exists_contDiff_inverse_add_one (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ s, 0 < deriv ψ s)
    (hp : ∀ s, ψ (s + 1) = ψ s + 1) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, ψ (χ t) = t) ∧ (∀ s, χ (ψ s) = s) ∧
      ∀ t, χ (t + 1) = χ t + 1 := by
  first
  | exact _root_.solution ψ hψ hd hp
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
