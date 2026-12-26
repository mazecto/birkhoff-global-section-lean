import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Theorems.Thm_FiniteEnergyPlane_enorm_le_eLpNorm_add_eLpNorm_fderiv_ball

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

private theorem norm_iteratedFDeriv_two_eq_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) (x : ℂ) : ‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := g) (x := x) (n := 1),
    ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ g) (x := x) (n := 0)]
  exact norm_iteratedFDeriv_zero

private theorem exists_norm_le_sobolevNorm_closedBall_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → E, ContDiffOn ℝ 2 g (closedBall 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖g z‖ ≤ ENNReal.ofReal C * DbarRegularity.sobolevNorm 1 p (ball 0 1) g ∧
        ENNReal.ofReal ‖fderivWithin ℝ g (closedBall 0 1) z‖ ≤
          ENNReal.ofReal C * DbarRegularity.sobolevNorm 2 p (ball 0 1) g := by
  obtain ⟨C, hC0, hC⟩ := enorm_le_eLpNorm_add_eLpNorm_fderiv_ball (E := E) p hp hp'
  obtain ⟨C', hC'0, hC'⟩ :=
    enorm_le_eLpNorm_add_eLpNorm_fderiv_ball (E := ℂ →L[ℝ] E) p hp hp'
  refine ⟨max C C', le_max_of_le_left hC0, fun g hg z hz => ?_⟩
  have hzcl : z ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball 0 one_ne_zero]
  haveI : (𝓝[ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzcl
  have hgB : ContDiffOn ℝ 2 g (ball 0 1) := hg.mono ball_subset_closedBall
  have hmono : ENNReal.ofReal C ≤ ENNReal.ofReal (max C C') :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmono' : ENNReal.ofReal C' ≤ ENNReal.ofReal (max C C') :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have h0 : eLpNorm (iteratedFDeriv ℝ 0 g) p (volume.restrict (ball (0 : ℂ) 1)) = eLpNorm g p (volume.restrict (ball (0 : ℂ) 1)) :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x =>
      norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := g) (x := x))
  have h1 : eLpNorm (iteratedFDeriv ℝ 1 g) p (volume.restrict (ball (0 : ℂ) 1)) = eLpNorm (fderiv ℝ g) p (volume.restrict (ball (0 : ℂ) 1)) :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
      rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := g) (x := x) (n := 0)]
      exact norm_iteratedFDeriv_zero)
  have h2 : eLpNorm (iteratedFDeriv ℝ 2 g) p (volume.restrict (ball (0 : ℂ) 1)) =
      eLpNorm (fderiv ℝ (fderiv ℝ g)) p (volume.restrict (ball (0 : ℂ) 1)) :=
    by
      rw [← eLpNorm_norm (iteratedFDeriv ℝ 2 g), ← eLpNorm_norm (fderiv ℝ (fderiv ℝ g))]
      congr 1; funext x; exact norm_iteratedFDeriv_two_eq_aux g x
  have hS1 : DbarRegularity.sobolevNorm 1 p (ball 0 1) g =
      eLpNorm g p (volume.restrict (ball (0 : ℂ) 1)) + eLpNorm (fderiv ℝ g) p (volume.restrict (ball (0 : ℂ) 1)) := by
    simp only [DbarRegularity.sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [h0, h1]
  have hS2 : eLpNorm (fderiv ℝ g) p (volume.restrict (ball (0 : ℂ) 1)) + eLpNorm (fderiv ℝ (fderiv ℝ g)) p (volume.restrict (ball (0 : ℂ) 1)) ≤
      DbarRegularity.sobolevNorm 2 p (ball 0 1) g := by
    simp only [DbarRegularity.sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [h1, h2, add_assoc]
    exact le_add_self
  constructor
  · rw [ofReal_norm]
    have hint : ∀ w ∈ ball (0 : ℂ) 1,
        ‖g w‖ₑ ≤ ENNReal.ofReal (max C C') * DbarRegularity.sobolevNorm 1 p (ball 0 1) g := by
      intro w hw
      rw [hS1]
      exact (hC g (hgB.of_le one_le_two) w hw).trans (by gcongr)
    have ht : Tendsto (fun w => ‖g w‖ₑ) (𝓝[ball (0 : ℂ) 1] z) (𝓝 ‖g z‖ₑ) :=
      ((hg.continuousOn.continuousWithinAt hz).mono ball_subset_closedBall).enorm
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall hint)
  · rw [ofReal_norm]
    have hd : ContDiffOn ℝ 1 (fderiv ℝ g) (ball 0 1) :=
      hgB.fderiv_of_isOpen isOpen_ball one_add_one_eq_two.le
    have hint : ∀ w ∈ ball (0 : ℂ) 1, ‖fderivWithin ℝ g (closedBall 0 1) w‖ₑ ≤
        ENNReal.ofReal (max C C') * DbarRegularity.sobolevNorm 2 p (ball 0 1) g := by
      intro w hw
      rw [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hw)]
      exact (hC' _ hd w hw).trans (mul_le_mul' hmono' hS2)
    have hU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) := by
      refine uniqueDiffOn_convex (convex_closedBall 0 1) ⟨0, ?_⟩
      exact interior_mono ball_subset_closedBall (by rw [isOpen_ball.interior_eq]; simp)
    have hcont : ContinuousOn (fderivWithin ℝ g (closedBall 0 1)) (closedBall 0 1) :=
      hg.continuousOn_fderivWithin hU one_le_two
    have ht : Tendsto (fun w => ‖fderivWithin ℝ g (closedBall 0 1) w‖ₑ)
        (𝓝[ball (0 : ℂ) 1] z) (𝓝 ‖fderivWithin ℝ g (closedBall 0 1) z‖ₑ) :=
      ((hcont.continuousWithinAt hz).mono ball_subset_closedBall).enorm
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall hint)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → E, ContDiffOn ℝ 2 g (closedBall 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖g z‖ ≤ ENNReal.ofReal C * DbarRegularity.sobolevNorm 1 p (ball 0 1) g ∧
        ENNReal.ofReal ‖fderivWithin ℝ g (closedBall 0 1) z‖ ≤
          ENNReal.ofReal C * DbarRegularity.sobolevNorm 2 p (ball 0 1) g :=
  exists_norm_le_sobolevNorm_closedBall_aux p hp hp'

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Sobolev sup bounds on the closed unit disk `D`, `2 < p < ∞`. There is a constant `C ≥ 0` such
that every map `g : ℂ → E` of class `C²` on `D` satisfies, at every `z ∈ D`,
`|g z| ≤ C ‖g‖_{W^{1,p}(D)}` and `‖Dg(z)‖ ≤ C ‖g‖_{W^{2,p}(D)}`, where `Dg` is the derivative within
`D` and the Sobolev norms are taken on the open disk. -/
theorem exists_norm_le_sobolevNorm_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → E, ContDiffOn ℝ 2 g (closedBall 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖g z‖ ≤ ENNReal.ofReal C * DbarRegularity.sobolevNorm 1 p (ball 0 1) g ∧
        ENNReal.ofReal ‖fderivWithin ℝ g (closedBall 0 1) z‖ ≤
          ENNReal.ofReal C * DbarRegularity.sobolevNorm 2 p (ball 0 1) g := by
  first
  | exact _root_.solution p hp hp'
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
