import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.Thm_FiniteEnergyPlane_isInXi_piXi_and_omega0_piXi
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_continuousAt_xiCoordC_prod
import Theorems.Thm_FiniteEnergyPlane_exists_ball_piDs_eq_zero_or_isolated
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma l39_omega0_eq (u v : V 1) : omega0 u v = HryniewiczCriterion.omega0 u v := by
  simp [omega0, HryniewiczCriterion.omega0, dot, j0, Fin.sum_univ_four]; ring

private lemma l39_xiCoordC_eq (H : V 1 → ℝ) (x v : V 1) :
    xiCoordC H x v =
      ((omega0 v (ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x))) : ℝ) : ℂ) +
        ((omega0 (ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x))) v : ℝ) : ℂ) *
          Complex.I := by
  rw [l39_omega0_eq, l39_omega0_eq]
  have hc : xiCoordC H x v =
      ⟨HryniewiczCriterion.omega0 v (HryniewiczCriterion.xiFrame2 H x),
        HryniewiczCriterion.omega0 (HryniewiczCriterion.xiFrame1 H x) v⟩ := rfl
  rw [hc]
  apply Complex.ext
  · simp; rfl
  · simp; rfl

private lemma l39_xiCoordC_add_smul (H : V 1 → ℝ) (x v v' : V 1) (a b : ℝ) :
    xiCoordC H x (a • v + b • v') = a * xiCoordC H x v + b * xiCoordC H x v' := by
  simp only [l39_xiCoordC_eq, l39_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

private lemma l39_xiCoordC_reeb (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) : xiCoordC H x (reeb H x) = 0 := by
  obtain ⟨h1, h2, -⟩ := (xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1).2.2 x (hH.2.2 x hx)
  have hR := (reeb_spec H hH x hx).2.2.2
  have e1 := hR _ h1.2
  have e2 := hR _ h2.2
  have e3 : ∀ a b : V 1, omega0 a b = - omega0 b a := by
    intro a b
    simp only [l39_omega0_eq, HryniewiczCriterion.omega0]; ring
  rw [l39_xiCoordC_eq, e2, e3, e1]; simp

private lemma l39_xiCoordC_piXi (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) (v : V 1) : xiCoordC H x (piXi H x v) = xiCoordC H x v := by
  have : piXi H x v = (1 : ℝ) • v + (-liouville x v) • reeb H x := by
    unfold piXi; module
  rw [this, l39_xiCoordC_add_smul, l39_xiCoordC_reeb H hH hx]; simp

private lemma l39_xiCoordC_zero (H : V 1 → ℝ) (x : V 1) : xiCoordC H x 0 = 0 := by
  have := l39_xiCoordC_add_smul H x 0 0 0 0
  simpa using this

/-- A tangent vector of `S` with zero `ξ`-coordinates is a multiple of the Reeb vector. -/
private lemma l39_piXi_eq_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x w : V 1}
    (hx : x ∈ energySurface H) (hw : fderiv ℝ H x w = 0) (h0 : xiCoordC H x w = 0) :
    piXi H x w = 0 := by
  have h1 := (isInXi_piXi_and_omega0_piXi H hH x hx w w hw hw).1
  rw [eq_xiCoordC_smul_xiFrame H hH hx h1, l39_xiCoordC_piXi H hH hx, h0]
  simp

private lemma l39_uniq : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)

private lemma l39_W_contDiffOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => proj H (u z)) (closedBall 0 1) := fun z hz =>
  (contDiffAt_aCoord_proj H hH _ (hu0 z hz)).2.comp_contDiffWithinAt z (hu z hz)

/-- Continuity of the coordinates of `Dw(z) v(z)` on the closed disk. -/
private lemma l39_coord_continuousOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (v : ℂ → ℂ) (hv : Continuous v) :
    ContinuousOn (fun z => xiCoordC H (proj H (u z))
      (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z (v z))) (closedBall 0 1) := by
  have hW := l39_W_contDiffOn H hH u hu hu0
  have hd := hW.continuousOn_fderivWithin l39_uniq (by simp)
  intro z hz
  have h1 : ContinuousWithinAt (fun z => (proj H (u z),
      fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z (v z))) (closedBall 0 1) z :=
    (hW.continuousOn z hz).prodMk ((hd z hz).clm_apply hv.continuousWithinAt)
  exact (continuousAt_xiCoordC_prod H hH (proj_mem_energySurface H hH _ (hu0 z hz))).comp_continuousWithinAt
    (f := fun z => (proj H (u z),
      fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z (v z))) h1

private lemma l39_fderivWithin_eq (f : ℂ → V 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fderivWithin ℝ f (closedBall 0 1) z = fderiv ℝ f z :=
  fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma l39z_exists_t {z : ℂ} (hz : ‖z‖ = 1) : ∃ t : ℝ, ccwLoop 1 t = z := by
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  unfold ccwLoop
  have : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
  rw [this]
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at this
  simpa using this

private lemma l39z_norm_ccwLoop (r t : ℝ) (hr : 0 ≤ r) : ‖ccwLoop r t‖ = r := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp [abs_of_nonneg hr]

private theorem l39_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hw : HasLoopWind (fun t => xiCoordC H (proj H (u (ccwLoop 1 t)))
      (piXi H (proj H (u (ccwLoop 1 t)))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) (ccwLoop 1 t) 1))) 0) :
    ∀ z ∈ ball (0 : ℂ) 1, piDs H u z ≠ 0 := by
  classical
  have hWS : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u z) ∈ energySurface H := fun z hz =>
    proj_mem_energySurface H hH _ (hu0 z hz)
  set G : ℂ → ℂ := fun z => xiCoordC H (proj H (u z))
      (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z 1) with hG
  have hGc : ContinuousOn G (closedBall 0 1) :=
    l39_coord_continuousOn H hH u hu hu0 (fun _ => 1) continuous_const
  have hGp : ∀ z ∈ ball (0 : ℂ) 1, G z = piDs H u z := by
    intro z hz
    simp only [hG, piDs, ds]
    rw [l39_xiCoordC_piXi H hH (hWS z (ball_subset_closedBall hz)), l39_fderivWithin_eq _ hz]
  have hcirc : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := fun t => by
    simp [l39z_norm_ccwLoop 1 t zero_le_one]
  have hwG : HasLoopWind (fun t => G (ccwLoop 1 t)) 0 := by
    convert hw using 2 with t
    exact (l39_xiCoordC_piXi H hH (hWS _ (hcirc t)) _).symm
  have hGs : ∀ z : ℂ, ‖z‖ = 1 → G z ≠ 0 := by
    intro z hz
    obtain ⟨t, rfl⟩ := l39z_exists_t hz
    exact hwG.2.2.1 t
  have hloc := fun z hz => exists_ball_piDs_eq_zero_or_isolated H hH J hJ (ball 0 1) isOpen_ball u
    (hu.mono ball_subset_closedBall) (fun z hz => hu0 z (ball_subset_closedBall hz)) hhol z hz
  -- `π ∂ₛu` does not vanish identically near any point
  set A : Set ℂ := {z | ∀ᶠ y in 𝓝 z, piDs H u y = 0} with hA
  have hAo : IsOpen A := isOpen_setOf_eventually_nhds
  have hnA : ∀ z ∈ ball (0 : ℂ) 1, z ∉ A := by
    intro z hz hzA
    have hsub : ball (0 : ℂ) 1 ⊆ A := by
      refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hAo ⟨z, hz, hzA⟩ ?_
      rintro y ⟨hyc, hyb⟩
      obtain ⟨r, hr, -, h | ⟨h, -⟩⟩ := hloc y hyb
      · exact mem_of_superset (ball_mem_nhds y hr) h
      · exfalso
        obtain ⟨x, hx, hxA⟩ := mem_closure_iff_nhds.1 hyc _ (ball_mem_nhds y hr)
        have h2 : ∀ᶠ q in 𝓝[≠] x, piDs H u q = 0 ∧ q ∈ ball y r ∧ q ≠ y := by
          have hb : ∀ᶠ q in 𝓝[≠] x, q ∈ ball y r :=
            Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)
          have ha : ∀ᶠ q in 𝓝[≠] x, piDs H u q = 0 :=
            Filter.Eventually.filter_mono nhdsWithin_le_nhds hxA
          refine ha.and (hb.and ?_)
          by_cases hxy : x = y
          · subst hxy; exact self_mem_nhdsWithin
          · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hxy)
        obtain ⟨q, hq1, hq2, hq3⟩ := h2.exists
        exact h q hq2 hq3 hq1
    have h1 : Set.EqOn G 0 (closedBall 0 1) :=
      Set.EqOn.of_subset_closure (s := ball 0 1)
        (fun y hy => (hGp y hy).trans (hsub hy).self_of_nhds) hGc continuousOn_const
        ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
    exact hGs 1 (by simp) (h1 (by simp))
  have hiso : ∀ z ∈ ball (0 : ℂ) 1, ∃ r > (0 : ℝ), ball z r ⊆ ball 0 1 ∧
      (∀ y ∈ ball z r, y ≠ z → piDs H u y ≠ 0) ∧
      (piDs H u z = 0 → ∃ m : ℤ, 1 ≤ m ∧ HasZeroIndex (piDs H u) z m) := by
    intro z hz
    obtain ⟨r, hr, hs, h | ⟨h, h'⟩⟩ := hloc z hz
    · exact absurd (mem_of_superset (ball_mem_nhds z hr) h) (hnA z hz)
    · exact ⟨r, hr, hs, h, h'⟩
  -- the zeros form a finite set
  set S : Set ℂ := {z ∈ closedBall (0 : ℂ) 1 | G z = 0} with hS
  have hSb : ∀ z ∈ S, z ∈ ball (0 : ℂ) 1 := by
    rintro z ⟨hz, h0⟩
    have h1 : ‖z‖ ≤ 1 := by simpa using hz
    have : ‖z‖ < 1 := lt_of_le_of_ne h1 fun h => hGs z h h0
    simpa using this
  have hfin : S.Finite := by
    by_contra hinf
    have hcl : IsClosed S := hGc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
    have hSK : IsCompact S := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl fun z hz => hz.1
    obtain ⟨x, hxS, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hSK subset_rfl
    obtain ⟨r, hr, hs, h, -⟩ := hiso x (hSb x hxS)
    rw [accPt_iff_nhds] at hx
    obtain ⟨y, ⟨hy1, hy2⟩, hyx⟩ := hx _ (ball_mem_nhds x hr)
    exact h y hy1 hyx ((hGp y (hs hy1)).symm.trans hy2.2)
  have hZ : ∀ z ∈ hfin.toFinset, ∃ m : ℤ, 1 ≤ m ∧ HasZeroIndex (piDs H u) z m := by
    intro z hz
    have hz' := hfin.mem_toFinset.1 hz
    obtain ⟨r, -, -, -, h⟩ := hiso z (hSb z hz')
    exact h ((hGp z (hSb z hz')).symm.trans hz'.2)
  choose! m hm1 hm2 using hZ
  have hsum := hasLoopWind_ccwLoop_eq_sum G hfin.toFinset 0 1 one_pos
    (fun p hp => hSb p (hfin.mem_toFinset.1 hp)) (hGc.mono Set.diff_subset)
    (fun z hz h0 => hz.2 (Finset.mem_coe.2 (hfin.mem_toFinset.2 ⟨hz.1, h0⟩))) m (by
      intro p hp
      have hpb := hSb p (hfin.mem_toFinset.1 hp)
      obtain ⟨-, r, hr, -, hwr⟩ := hm2 p hp
      obtain ⟨r', hr', hs, -⟩ := hiso p hpb
      refine ⟨min r r', lt_min hr hr', fun σ hσ => ?_⟩
      have := hwr σ ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩
      convert this using 2 with t
      refine hGp _ (hs ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, l39z_norm_ccwLoop σ t hσ.1.le]
      exact hσ.2.trans_le (min_le_right _ _))
  have hs0 : ∑ p ∈ hfin.toFinset, m p = 0 := by
    refine hasLoopWind_unique hsum ?_
    simpa using hwG
  intro z hz h0
  have hzS : z ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨ball_subset_closedBall hz, (hGp z hz).trans h0⟩
  have := Finset.sum_pos (fun p hp => lt_of_lt_of_le one_pos (hm1 p hp)) ⟨z, hzS⟩
  omega

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hw : HasLoopWind (fun t => xiCoordC H (proj H (u (ccwLoop 1 t)))
      (piXi H (proj H (u (ccwLoop 1 t)))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) (ccwLoop 1 t) 1))) 0) :
    ∀ z ∈ ball (0 : ℂ) 1, piDs H u z ≠ 0 :=
  l39_zero H hH J hJ u hu hu0 hhol hw

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `u` be a `J̃`-holomorphic disk without punctures, smooth on the closed unit disk and avoiding `0` there,
and let `w = proj ∘ u`. If the loop `t ↦ π ∂ₛw(e^{2πit})` on the unit circle (derivative within the closed disk,
coordinates in the global frame of `ξ`) is nowhere zero with winding number `0`, then `π ∂ₛw` vanishes nowhere in
the open unit disk. -/
theorem piDs_ne_zero_of_hasLoopWind_fderivWithin_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hw : HasLoopWind (fun t => xiCoordC H (proj H (u (ccwLoop 1 t)))
      (piXi H (proj H (u (ccwLoop 1 t)))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) (ccwLoop 1 t) 1))) 0) :
    ∀ z ∈ ball (0 : ℂ) 1, piDs H u z ≠ 0 := by
  first
  | exact _root_.solution H hH J hJ u hu hu0 hhol hw
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
