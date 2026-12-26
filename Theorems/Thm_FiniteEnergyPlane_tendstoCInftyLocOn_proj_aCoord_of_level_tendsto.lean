import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_JHolomorphic_tendstoCInftyLocOn_prodMk
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_scaleToS_of_level_tendsto

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem pa_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (U : Set X) :
    JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => g) g U := fun K _ _ m =>
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

private theorem pa_pos {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).1

private theorem pa_smooth {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ContDiffOn ℝ ∞ (scaleToS H) {y : V n | y ≠ 0} := fun y hy => by
  have h1 : ContDiffAt ℝ ∞ (fun z => Real.exp (-2 * aCoord H z)) y :=
    (contDiffAt_const.mul (contDiffAt_aCoord_proj H hH y hy).1).exp
  refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [isOpen_ne.mem_nhds hy] with z hz
  rw [aCoord, show -2 * (-Real.log (scaleToS H z) / 2) = Real.log (scaleToS H z) by ring,
    Real.exp_log (pa_pos H hH z hz)]

private theorem tendstoCInftyLocOn_proj_aCoord_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => proj (Hs k)) (proj H) {y : V n | y ≠ 0} ∧
      JHolomorphic.TendstoCInftyLocOn (fun k => aCoord (Hs k)) (aCoord H) {y : V n | y ≠ 0} := by
  have hO : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  have hs := tendstoCInftyLocOn_scaleToS_of_level_tendsto H hH Hs hHs hconv
  constructor
  · have hp := JHolomorphic.tendstoCInftyLocOn_prodMk hO _ _ (fun _ y => y) (fun y => y)
      (fun k => pa_smooth (Hs k) (hHs k)) (pa_smooth H hH) (fun _ => contDiffOn_id) contDiffOn_id hs (pa_const _ _)
    have hm : ContDiff ℝ ∞ (fun q : ℝ × V n => q.1 • q.2) := contDiff_fst.smul contDiff_snd
    exact tendstoCInftyLocOn_comp hO isOpen_univ _ _ (fun _ q => q.1 • q.2) (fun q => q.1 • q.2)
      (fun k => (pa_smooth (Hs k) (hHs k)).prodMk contDiffOn_id) ((pa_smooth H hH).prodMk contDiffOn_id)
      (fun _ => hm.contDiffOn) hm.contDiffOn (fun _ _ _ => trivial) (fun _ _ => trivial) hp (pa_const _ _)
  · have hm : ContDiffOn ℝ ∞ (fun q : ℝ => -Real.log q / 2) (Set.Ioi 0) :=
      ((contDiffOn_id.log fun x hx => (Set.mem_Ioi.1 hx).ne').neg).div_const 2
    exact tendstoCInftyLocOn_comp hO isOpen_Ioi _ _ (fun _ q => -Real.log q / 2) (fun q => -Real.log q / 2)
      (fun k => pa_smooth (Hs k) (hHs k)) (pa_smooth H hH)
      (fun _ => hm) hm (fun k y hy => pa_pos (Hs k) (hHs k) y hy) (fun y hy => pa_pos H hH y hy) hs (pa_const _ _)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => proj (Hs k)) (proj H) {y : V n | y ≠ 0} ∧
      JHolomorphic.TendstoCInftyLocOn (fun k => aCoord (Hs k)) (aCoord H) {y : V n | y ≠ 0} :=
  tendstoCInftyLocOn_proj_aCoord_of_level_tendsto_aux H hH Hs hHs hconv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Convergence of the symplectization coordinates of converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`,
with strictly star-shaped levels. Then the radial projections `proj (Hs k)` and the coordinates `aCoord (Hs k)` converge to
`proj H` and `aCoord H` in `C^∞_loc(V n \ {0})`. -/
theorem tendstoCInftyLocOn_proj_aCoord_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => proj (Hs k)) (proj H) {y : V n | y ≠ 0} ∧
      JHolomorphic.TendstoCInftyLocOn (fun k => aCoord (Hs k)) (aCoord H) {y : V n | y ≠ 0} := by
  first
  | exact _root_.solution H hH Hs hHs hconv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
