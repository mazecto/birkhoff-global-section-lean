import Definitions.Def_FiniteEnergyPlane_Setting

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `dλ`-energy concentrated near a point tends to zero. -/
private theorem tendsto_dlambdaEnergy_inter_ball_aux {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (s : Set ℂ)
    (hs : MeasurableSet s) (c : ℂ) (h1 : dlambdaEnergy H (s ∩ ball c 1) u ≠ ⊤) :
    Tendsto (fun r : ℝ => dlambdaEnergy H (s ∩ ball c r) u) (𝓝[>] 0) (𝓝 0) := by
  set μ := volume.withDensity (fun z => ENNReal.ofReal (dlambdaDensity H u z)) with hμ
  have hmeas : ∀ r : ℝ, MeasurableSet (s ∩ ball c r) := fun r => hs.inter measurableSet_ball
  have hE : ∀ r : ℝ, dlambdaEnergy H (s ∩ ball c r) u = μ (s ∩ ball c r) := fun r =>
    (withDensity_apply _ (hmeas r)).symm
  have h := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝ => s ∩ ball c r)
    (a := 0) (fun r _ => (hmeas r).nullMeasurableSet)
    (fun i j _ hij x hx => ⟨hx.1, ball_subset_ball hij hx.2⟩)
    ⟨1, one_pos, by rw [← hE]; exact h1⟩
  have hI : (⋂ r > (0 : ℝ), s ∩ ball c r) ⊆ {c} := by
    intro x hx
    simp only [Set.mem_iInter] at hx
    by_contra hxc
    have hpos : 0 < dist x c := dist_pos.2 hxc
    exact lt_irrefl _ (mem_ball.1 (hx _ hpos).2)
  have h0 : μ (⋂ r > (0 : ℝ), s ∩ ball c r) = 0 :=
    measure_mono_null hI (withDensity_absolutelyContinuous _ _ (measure_singleton c))
  rw [h0] at h
  exact h.congr fun r => (hE r).symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (s : Set ℂ)
    (hs : MeasurableSet s) (c : ℂ) (h1 : dlambdaEnergy H (s ∩ ball c 1) u ≠ ⊤) :
    Tendsto (fun r : ℝ => dlambdaEnergy H (s ∩ ball c r) u) (𝓝[>] 0) (𝓝 0) :=
  tendsto_dlambdaEnergy_inter_ball_aux H u s hs c h1

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `dλ`-energy concentrated near a point tends to zero. If `s ⊆ ℂ` is measurable and the
`dλ`-energy of `u` on `s ∩ B(c, 1)` is finite, then the `dλ`-energy of `u` on `s ∩ B(c, r)` tends
to `0` as `r → 0⁺`. -/
theorem tendsto_dlambdaEnergy_inter_ball {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (s : Set ℂ)
    (hs : MeasurableSet s) (c : ℂ) (h1 : dlambdaEnergy H (s ∩ ball c 1) u ≠ ⊤) :
    Tendsto (fun r : ℝ => dlambdaEnergy H (s ∩ ball c r) u) (𝓝[>] 0) (𝓝 0) := by
  first
  | exact _root_.solution H u s hs c h1
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
