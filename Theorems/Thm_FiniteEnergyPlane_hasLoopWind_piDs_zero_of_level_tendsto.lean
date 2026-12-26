import Definitions.Def_FiniteEnergyPlane_Winding
import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_tendstoLocallyUniformlyOn_piDs_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_piDs_ne_zero_of_isFastPlane
import Theorems.Thm_FiniteEnergyPlane_piDs_shiftA_comp_affine
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn

section


open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open FiniteEnergyPlane

namespace UEDW

private lemma ccw_norm {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : ‖ccwLoop ρ t‖ = ρ := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]

private lemma ccw_periodic (ρ : ℝ) : Function.Periodic (ccwLoop ρ) 1 := fun t => by
  unfold ccwLoop
  have : ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I = ((2 * π * t : ℝ) : ℂ) * Complex.I +
      2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma ccw_continuous (ρ : ℝ) : Continuous (ccwLoop ρ) := by unfold ccwLoop; fun_prop

end UEDW

namespace FiniteEnergyPlane

open UEDW

private theorem hasLoopWind_piDs_zero_of_level_tendsto_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFastPlane (Hs k) (Js k) (u k))
    (W : Set ℂ) (hW : IsOpen W) (w : ℂ → V 1) (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w W)
    (ρ : ℝ) (hρ : 0 < ρ) (hmem : ∀ t : ℝ, ccwLoop ρ t ∈ W)
    (hne : ∀ t : ℝ, piDs H w (ccwLoop ρ t) ≠ 0) :
    HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0 := by
  obtain ⟨-, hpc, hun⟩ := tendstoLocallyUniformlyOn_piDs_of_level_tendsto H hH Hs hHs hconv W hW
    (fun k z => c k • u k z) w
    (fun k => ⟨((contDiff_const_smul (c k)).comp_contDiffOn (hu k).1.1).mono (Set.subset_univ _),
      fun z _ => smul_ne_zero (hc k).ne' ((hu k).1.2.1 z trivial)⟩) hw hw0 hvw
  -- the approximating planes have winding number zero
  have h0 : ∀ k, HasLoopWind (fun t => piDs (Hs k) (fun z => c k • u k z) (ccwLoop ρ t)) 0 := by
    intro k
    obtain ⟨hcont, -, -⟩ := tendstoLocallyUniformlyOn_piDs_of_level_tendsto (Hs k) (hHs k)
      (fun _ => Hs k) (fun _ => hHs k)
      (fun K _ _ m => Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun _ x _ => by simpa using hε) Set.univ isOpen_univ
      (fun _ z => c k • u k z) (fun z => c k • u k z)
      (fun _ => ⟨(contDiff_const_smul (c k)).comp_contDiffOn (hu k).1.1,
        fun z _ => smul_ne_zero (hc k).ne' ((hu k).1.2.1 z trivial)⟩)
      ((contDiff_const_smul (c k)).comp_contDiffOn (hu k).1.1)
      (fun z _ => smul_ne_zero (hc k).ne' ((hu k).1.2.1 z trivial))
      (fun K _ _ m => Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun _ x _ => by simpa using hε)
    obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn (Hs k) (hHs k) (Js k) (hJs k)
    have hnz : ∀ z, piDs (Hs k) (fun z => c k • u k z) z ≠ 0 := by
      intro z
      have h1 := piDs_shiftA_comp_affine (Hs k) (hHs k) (u k) (Real.log (c k) / 2) 1 0 z
        (Eventually.of_forall fun y => (hu k).1.2.1 y trivial)
        (((hprojs.contDiffAt ((isOpen_ne : IsOpen {y : V 1 | y ≠ 0}).mem_nhds
          ((hu k).1.2.1 _ trivial))).comp _
          ((hu k).1.1.contDiffAt Filter.univ_mem)).differentiableAt (by simp))
      have h2 : (fun w => shiftA (Real.log (c k) / 2) (u k) (0 + ((1:ℝ) : ℂ) * w)) =
          fun z => c k • u k z := by
        funext z
        simp only [shiftA, Complex.ofReal_one, one_mul, zero_add]
        rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_log (hc k)]
      rw [h2] at h1
      rw [h1]
      simpa using piDs_ne_zero_of_isFastPlane (Hs k) (hHs k) (Js k) (hJs k) (u k) (hu k) z
    have h := hasLoopWind_ccwLoop_eq_sum (piDs (Hs k) (fun z => c k • u k z)) ∅ 0 ρ hρ (by simp)
      ((hcont 0).mono (Set.subset_univ _)) (fun z _ => hnz z) (fun _ => 0) (by simp)
    simpa using h
  -- compare on the circle
  have hKc : IsCompact (Set.range (ccwLoop ρ)) :=
    (ccw_periodic ρ).compact_of_continuous one_ne_zero (ccw_continuous ρ)
  have hKW : Set.range (ccwLoop ρ) ⊆ W := Set.range_subset_iff.2 hmem
  obtain ⟨_, ⟨t₀, rfl⟩, hmin⟩ := hKc.exists_isMinOn (Set.range_nonempty _) (hpc.mono hKW).norm
  have hm : 0 < ‖piDs H w (ccwLoop ρ t₀)‖ := norm_pos_iff.2 (hne t₀)
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).1 hun _ hKW hKc
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 hU _ hm).exists
  refine hasLoopWind_of_re_conj_mul_pos (h0 k)
    (hpc.comp_continuous (ccw_continuous ρ) hmem) (fun t => by simp only [ccw_periodic ρ t])
    (fun t => ?_)
  have h1 := hk _ ⟨t, rfl⟩
  have h2 : ‖piDs H w (ccwLoop ρ t₀)‖ ≤ ‖piDs H w (ccwLoop ρ t)‖ := hmin ⟨t, rfl⟩
  rw [dist_eq_norm] at h1
  set f := piDs H w (ccwLoop ρ t)
  set g := piDs (Hs k) (fun z => c k • u k z) (ccwLoop ρ t)
  have h3 : ‖f - g‖ < ‖f‖ := h1.trans_le h2
  have h4 : (starRingEnd ℂ g * f).re = ‖f‖ ^ 2 - (starRingEnd ℂ (f - g) * f).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  have h5 : (starRingEnd ℂ (f - g) * f).re ≤ ‖f - g‖ * ‖f‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  rw [h4]
  nlinarith [norm_nonneg (f - g)]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFastPlane (Hs k) (Js k) (u k))
    (W : Set ℂ) (hW : IsOpen W) (w : ℂ → V 1) (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w W)
    (ρ : ℝ) (hρ : 0 < ρ) (hmem : ∀ t : ℝ, ccwLoop ρ t ∈ W)
    (hne : ∀ t : ℝ, piDs H w (ccwLoop ρ t) ≠ 0) :
    HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0 :=
  hasLoopWind_piDs_zero_of_level_tendsto_aux H hH Hs hHs hconv Js hJs u hu W hW w hw hw0 c hc hvw ρ hρ hmem hne

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Winding number of the contact part for limits of fast planes along converging levels. Let
`Hs k → H` in `C^∞_loc(ℝ⁴)`, with strictly star-shaped levels, let `u k` be fast finite-energy planes
for `(Hs k, Js k)`, and let the rescaled maps `c k • u k` converge in `C^∞_loc(W)` to a smooth nowhere
zero map `w`. If the circle `|z| = ρ` lies in `W` and `π ∂ₛw` has no zeros on it, then `π ∂ₛw` (in the
global frame of `ξ`) has winding number `0` along this circle. -/
theorem hasLoopWind_piDs_zero_of_level_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFastPlane (Hs k) (Js k) (u k))
    (W : Set ℂ) (hW : IsOpen W) (w : ℂ → V 1) (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w W)
    (ρ : ℝ) (hρ : 0 < ρ) (hmem : ∀ t : ℝ, ccwLoop ρ t ∈ W)
    (hne : ∀ t : ℝ, piDs H w (ccwLoop ρ t) ≠ 0) :
    HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0 := by
  first
  | exact _root_.solution H hH Hs hHs hconv Js hJs u hu W hW w hw hw0 c hc hvw ρ hρ hmem hne
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
