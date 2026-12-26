import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_proj_aCoord_of_level_tendsto
import Theorems.Thm_JHolomorphic_tendsto_fderiv_of_tendstoCInftyLocOn

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem gl_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {ι : Type*} {l : Filter ι} {A : ι → Y →L[ℝ] Z} {A₀ : Y →L[ℝ] Z}
    {B : ι → X →L[ℝ] Y} {B₀ : X →L[ℝ] Y} (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun i => ‖(A i).comp (B i)‖) l (𝓝 ‖A₀.comp B₀‖) := by
  have h2 := (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := X) (F := Y) (G := Z)).continuous.tendsto (A₀, B₀)
  exact (h2.comp (hA.prodMk_nhds hB)).norm

private theorem gl_eq {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V n) (z : ℂ)
    (hu : DifferentiableAt ℝ u z) (hne : u z ≠ 0) :
    gradNorm H u z = ‖(fderiv ℝ (aCoord H) (u z)).comp (fderiv ℝ u z)‖ +
        ‖(fderiv ℝ (proj H) (u z)).comp (fderiv ℝ u z)‖ := by
  obtain ⟨h1, h2⟩ := contDiffAt_aCoord_proj H hH _ hne
  unfold gradNorm
  rw [show (fun z => aCoord H (u z)) = aCoord H ∘ u from rfl,
    show (fun z => proj H (u z)) = proj H ∘ u from rfl,
    fderiv_comp z (h1.differentiableAt (by simp)) hu, fderiv_comp z (h2.differentiableAt (by simp)) hu]

private theorem tendsto_gradNorm_of_level_tendsto_aux {ι : Type*} {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (W : Set ℂ) (hW : IsOpen W)
    (v : ℕ → ℂ → V n) (w : ℂ → V n) (hv : ∀ᶠ k in atTop, ∀ z ∈ W, DifferentiableAt ℝ (v k) z ∧ v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0) (hvw : JHolomorphic.TendstoCInftyLocOn v w W)
    (l : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ l atTop) (z : ι → ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ W) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => aCoord (Hs (κ i)) (v (κ i) (z i))) l (𝓝 (aCoord H (w z₀))) ∧
      Tendsto (fun i => gradNorm (Hs (κ i)) (v (κ i)) (z i)) l (𝓝 (gradNorm H w z₀)) := by
  obtain ⟨hcp, hca⟩ := tendstoCInftyLocOn_proj_aCoord_of_level_tendsto H hH Hs hHs hconv
  have hOo : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  obtain ⟨h1, h2⟩ := JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn hW _ _ hw hvw l κ hκ z z₀ hz₀ hz
  have hA := JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn hOo _ _
    (fun y hy => (contDiffAt_aCoord_proj H hH y hy).1.contDiffWithinAt) hca l κ hκ _ _ (hw0 z₀ hz₀) h1
  have hP := JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn hOo _ _
    (fun y hy => (contDiffAt_aCoord_proj H hH y hy).2.contDiffWithinAt) hcp l κ hκ _ _ (hw0 z₀ hz₀) h1
  refine ⟨hA.1, ?_⟩
  rw [gl_eq H hH w z₀ ((hw.contDiffAt (hW.mem_nhds hz₀)).differentiableAt (by simp)) (hw0 z₀ hz₀)]
  refine ((gl_comp hA.2 h2).add (gl_comp hP.2 h2)).congr' ?_
  filter_upwards [hκ.eventually hv, hz.eventually (hW.mem_nhds hz₀)] with i hi hzi
  exact (gl_eq _ (hHs _) _ _ (hi _ hzi).1 (hi _ hzi).2).symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {ι : Type*} {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (W : Set ℂ) (hW : IsOpen W)
    (v : ℕ → ℂ → V n) (w : ℂ → V n) (hv : ∀ᶠ k in atTop, ∀ z ∈ W, DifferentiableAt ℝ (v k) z ∧ v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0) (hvw : JHolomorphic.TendstoCInftyLocOn v w W)
    (l : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ l atTop) (z : ι → ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ W) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => aCoord (Hs (κ i)) (v (κ i) (z i))) l (𝓝 (aCoord H (w z₀))) ∧
      Tendsto (fun i => gradNorm (Hs (κ i)) (v (κ i)) (z i)) l (𝓝 (gradNorm H w z₀)) :=
  tendsto_gradNorm_of_level_tendsto_aux H hH Hs hHs hconv W hW v w hv hw hw0 hvw l κ hκ z z₀ hz₀ hz

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The size of the derivative passes to limits, for converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`, with
strictly star-shaped levels, and let nonvanishing smooth maps `v k` converge to `w` in `C^∞_loc(W)`. If `κ i → ∞` and
`z i → z₀ ∈ W` along a filter, then `aCoord (Hs (κ i)) (v (κ i) (z i)) → aCoord H (w z₀)` and
`gradNorm (Hs (κ i)) (v (κ i)) (z i) → gradNorm H w z₀`. -/
theorem tendsto_gradNorm_of_level_tendsto {ι : Type*} {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (W : Set ℂ) (hW : IsOpen W)
    (v : ℕ → ℂ → V n) (w : ℂ → V n) (hv : ∀ᶠ k in atTop, ∀ z ∈ W, DifferentiableAt ℝ (v k) z ∧ v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0) (hvw : JHolomorphic.TendstoCInftyLocOn v w W)
    (l : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ l atTop) (z : ι → ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ W) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => aCoord (Hs (κ i)) (v (κ i) (z i))) l (𝓝 (aCoord H (w z₀))) ∧
      Tendsto (fun i => gradNorm (Hs (κ i)) (v (κ i)) (z i)) l (𝓝 (gradNorm H w z₀)) := by
  first
  | exact _root_.solution H hH Hs hHs hconv W hW v w hv hw hw0 hvw l κ hκ z z₀ hz₀ hz
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
