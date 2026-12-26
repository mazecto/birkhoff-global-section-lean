import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

section




namespace FiniteEnergyPlane

open Filter Topology

private theorem fderivWithin_halfDisk_one_mem_of_real_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E)
    (hu : DifferentiableOn ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L) (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z.im = 0) :
    fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1 ∈ L := by
  set D : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} with hD
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = (x : ℂ) :=
    ⟨z.re, Complex.ext (by simp) (by simp [hz0])⟩
  have hzD : ((x : ℂ)) ∈ D := ⟨hz, by simp⟩
  have hd := (hu _ hzD).hasFDerivWithinAt
  have hx : |x| < 1 := by simpa [Complex.norm_real] using hz
  have hnhds : {t : ℝ | |t| < 1} ∈ 𝓝 x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  have hmaps : Set.MapsTo (fun t : ℝ => (t : ℂ)) {t : ℝ | |t| < 1} D := fun t ht =>
    ⟨by simpa [Complex.norm_real] using ht, by simp⟩
  have hc : HasFDerivWithinAt (fun t : ℝ => u (t : ℂ))
      ((fderivWithin ℝ u D (x : ℂ)).comp Complex.ofRealCLM) {t : ℝ | |t| < 1} x :=
    hd.comp x Complex.ofRealCLM.hasFDerivWithinAt hmaps
  have hder : HasDerivAt (fun t : ℝ => u (t : ℂ)) (fderivWithin ℝ u D (x : ℂ) 1) x := by
    have := (hc.hasFDerivAt hnhds).hasDerivAt
    simpa using this
  have hsl := hasDerivAt_iff_tendsto_slope.1 hder
  refine hLc.mem_of_tendsto hsl ?_
  have hev : ∀ᶠ t in 𝓝[≠] x, |t| < 1 := nhdsWithin_le_nhds hnhds
  filter_upwards [hev] with t ht
  rw [slope_def_module]
  refine L.smul_mem _ (L.sub_mem ?_ ?_)
  · exact hbdry _ (by simpa [Complex.norm_real] using ht) (by simp)
  · exact hbdry _ hz (by simp)

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E)
    (hu : DifferentiableOn ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L) (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z.im = 0) :
    fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1 ∈ L :=
  fderivWithin_halfDisk_one_mem_of_real_aux L hLc u hu hbdry z hz hz0

end

namespace FiniteEnergyPlane

/-- Let `u` be a map from the half-disk `D⁺ = {|z| < 1, Im z ≥ 0}` to a real normed space `E`,
differentiable within `D⁺` at every point, and taking values in a closed subspace `L ⊆ E` at every
real point of `D⁺`. Then at every real point `z` of `D⁺` the derivative of `u` within `D⁺` in the
real direction lies in `L`. -/
theorem fderivWithin_halfDisk_one_mem_of_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E)
    (hu : DifferentiableOn ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L) (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z.im = 0) :
    fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1 ∈ L := by
  first
  | exact _root_.solution L hLc u hu hbdry z hz hz0
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
