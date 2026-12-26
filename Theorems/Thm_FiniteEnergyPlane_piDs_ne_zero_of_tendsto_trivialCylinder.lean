import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_piDs_ne_zero_of_hasLoopWind_fderivWithin_zero
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_fderivWithin_zero_of_isDiskCurve

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma l39_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

/-- Points of `S` near the boundary of the disk `e` come from parameters near the unit circle. -/
private lemma l39_gap (H : V 1 → ℝ) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : r < 1) :
    ∃ ε > 0, ∀ z ∈ closedBall (0 : ℂ) r, ∀ y ∈ e '' sphere (0 : ℂ) 1, ε ≤ dist y (e z) := by
  have hcont : Continuous e := he.1.continuous
  have h1 : IsCompact (e '' closedBall (0 : ℂ) r) := (isCompact_closedBall 0 r).image hcont
  have h2 : IsClosed (e '' sphere (0 : ℂ) 1) := ((isCompact_sphere 0 1).image hcont).isClosed
  have hd : Disjoint (e '' closedBall (0 : ℂ) r) (e '' sphere (0 : ℂ) 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have ha' : ‖a‖ ≤ r := by simpa using ha
    have hb' : ‖b‖ = 1 := by simpa using hb
    have : b = a := he.2.2.2.1 (by simpa [hb'] using he.2.1)
      (by simpa using lt_of_le_of_lt ha' (hr.trans he.2.1)) hab
    rw [this] at hb'; linarith
  obtain ⟨ε, hε, h⟩ := hd.exists_thickenings h1 h2
  refine ⟨ε, hε, fun z hz y hy => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact (Set.disjoint_left.1 h) (self_subset_thickening hε _ ⟨z, hz, rfl⟩)
    (mem_thickening_iff.2 ⟨y, hy, by rwa [dist_comm]⟩)

private theorem l39_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsDiskCurve H J e z₀ (ball 0 1) ∅ (u n))
    (hconv : TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0}) :
    ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, piDs H (u n) z ≠ 0 := by
  obtain ⟨⟨ρ, hemb, hell⟩, himg, -, -, ⟨δ, hδ, hR⟩, -⟩ := he
  obtain ⟨ε, hε, hgap⟩ := l39_gap H e ρ hemb (1 - δ) (by linarith)
  have hS : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 \ {0} := by
    intro z hz
    have : ‖z‖ = 1 := by simpa using hz
    refine ⟨sphere_subset_closedBall hz, ?_⟩
    rintro rfl
    simp at this
  have h0 := hconv _ hS (isCompact_sphere 0 1) 0
  rw [Metric.tendstoUniformlyOn_iff] at h0
  filter_upwards [h0 ε hε] with n hn
  obtain ⟨-, hs, hne, hhol, -, c, hc⟩ := id (hu n)
  simp only [Finset.coe_empty, Set.diff_empty] at hs hne hhol
  refine piDs_ne_zero_of_hasLoopWind_fderivWithin_zero H hH J hJ (u n) hs hne hhol
    (hasLoopWind_fderivWithin_zero_of_isDiskCurve H hH J hJ e ρ hemb z₀ hell (u n) (hu n) c hc ?_)
  intro t
  have hct : ‖c t‖ < 1 := by simpa using (hc.1 t).1
  refine hR (c t) ?_ hct
  by_contra hle
  push_neg at hle
  have hz : ccwLoop 1 t ∈ sphere (0 : ℂ) 1 := by simpa using l39_norm_ccwLoop t
  have h1 := hn _ hz
  have h2 : trivialCylinder P (ccwLoop 1 t) ∈ e '' sphere (0 : ℂ) 1 := by
    rw [himg]
    refine ⟨P.T * Complex.arg (ccwLoop 1 t) / (2 * π), ?_⟩
    unfold trivialCylinder
    rw [l39_norm_ccwLoop, Real.one_rpow, one_smul]
  have h3 := hgap (c t) (by simpa using hle) _ h2
  rw [← (hc.1 t).2] at h3
  have h4 : dist (iteratedFDerivWithin ℝ 0 (trivialCylinder P) (closedBall 0 1) (ccwLoop 1 t))
      (iteratedFDerivWithin ℝ 0 (u n) (closedBall 0 1) (ccwLoop 1 t)) =
      dist (trivialCylinder P (ccwLoop 1 t)) (u n (ccwLoop 1 t)) := by
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
    exact LinearIsometryEquiv.dist_map _ _ _
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsDiskCurve H J e z₀ (ball 0 1) ∅ (u n))
    (hconv : TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0}) :
    ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, piDs H (u n) z ≠ 0 :=
  l39_main H hH J hJ P e z₀ he u hu hconv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), Lemma 3.9; Hryniewicz (2012), Lemma 5.9. Let `e` be a special spanning disk for `P`, and let
`u_n` be `J̃`-holomorphic disks with boundary in the interior of `e`, winding once around `e z₀`, that converge in
`C^∞_loc` on the closed disk minus `0` to the trivial cylinder over `P`. For all large `n`, the `ξ`-component of
the derivative of `u_n` vanishes nowhere in the open disk. -/
theorem piDs_ne_zero_of_tendsto_trivialCylinder (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsDiskCurve H J e z₀ (ball 0 1) ∅ (u n))
    (hconv : TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0}) :
    ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, piDs H (u n) z ≠ 0 := by
  first
  | exact _root_.solution H hH J hJ P e z₀ he u hu hconv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
