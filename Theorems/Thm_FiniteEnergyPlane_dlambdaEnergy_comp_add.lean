import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib

section




/-! The `dλ`-energy under a translation `z ↦ z + B` of the domain. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem dlambdaEnergy_comp_add_aux {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (B : ℂ) (s : Set ℂ) :
    dlambdaEnergy H s (fun z => u (z + B)) = dlambdaEnergy H ((fun y => y + B) '' s) u := by
  have hd : ∀ z, dlambdaDensity H (fun z => u (z + B)) z = dlambdaDensity H u (z + B) := by
    intro z
    unfold dlambdaDensity ds dt
    rw [fderiv_comp_add_right (f := fun y => proj H (u y)) B]
  unfold dlambdaEnergy
  simp_rw [hd]
  exact (measurePreserving_add_right volume B).setLIntegral_comp_emb
    (MeasurableEquiv.addRight B).measurableEmbedding
    (fun z => ENNReal.ofReal (dlambdaDensity H u z)) s

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (B : ℂ) (s : Set ℂ) :
    dlambdaEnergy H s (fun z => u (z + B)) = dlambdaEnergy H ((fun y => y + B) '' s) u :=
  dlambdaEnergy_comp_add_aux H u B s

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `B ∈ ℂ` and `u : ℂ → V n`. For every `s ⊆ ℂ`, the `dλ`-energy of `z ↦ u (z + B)` on `s`
equals the `dλ`-energy of `u` on the translate `s + B`. -/
theorem dlambdaEnergy_comp_add {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (B : ℂ) (s : Set ℂ) :
    dlambdaEnergy H s (fun z => u (z + B)) = dlambdaEnergy H ((fun y => y + B) '' s) u := by
  first
  | exact _root_.solution H u B s
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
