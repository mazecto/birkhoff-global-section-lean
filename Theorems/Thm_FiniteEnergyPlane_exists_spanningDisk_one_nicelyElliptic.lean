import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Theorems.Thm_FiniteEnergyPlane_exists_disk_nondegenerate_no_connection
import Theorems.Thm_FiniteEnergyPlane_exists_disk_nicelyElliptic
import Theorems.Thm_FiniteEnergyPlane_exists_disk_cancel_zeros
import Theorems.Thm_FiniteEnergyPlane_sum_sign_det_eq_one
import Theorems.Thm_FiniteEnergyPlane_selfLinking_eq_neg_sum_sign
import Theorems.Thm_FiniteEnergyPlane_charField_eq_zero_of_periodic
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Add
import Theorems.Thm_FiniteEnergyPlane_exists_integralCurve_elliptic_saddle_same_sign
import Theorems.Thm_FiniteEnergyPlane_exists_pos_encard_zeros_le_of_norm_sub_le
import Theorems.Thm_FiniteEnergyPlane_exists_pos_norm_charField_sub_le
import Theorems.Thm_FiniteEnergyPlane_tendsto_atBot_of_leavesIssueFrom
import Theorems.Thm_FiniteEnergyPlane_eq_of_charField_eq_zero
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Theorems.Thm_FiniteEnergyPlane_omega0_ds_dt_ne_zero_of_charField_eq_zero

section




/-! Drafting check for stage 6.8: D1 (`exists_spanningDisk_one_nicelyElliptic`) from items 3-7 and T.
Connectors are statements on planar fields only: `C0` (nonzero trace), `C1` (count stability), `C2` (ODE uniqueness),
`C3` (a cancellable pair exists), `C6` (finitely many nondegenerate zeros). -/
namespace FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real ComplexConjugate

/-! ### linear algebra and conjugation -/

private theorem liou_add (x v w : V 1) : liouville x (v + w) = liouville x v + liouville x w := by
  simp only [liouville, omega0, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

private theorem liou_smul (x v : V 1) (a : ℝ) : liouville x (a • v) = a * liouville x v := by
  simp only [liouville, omega0, dot, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem liou_neg (x v : V 1) : liouville x (-v) = -liouville x v := by
  have := liou_smul x v (-1)
  simpa using this

private theorem liou_fderiv (e : ℂ → V 1) (z w : ℂ) :
    liouville (e z) (fderiv ℝ e z w) = w.re * liouville (e z) (ds e z) + w.im * liouville (e z) (dt e z) := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, liou_add, liou_smul, liou_smul]
  rfl

private theorem liou_rot (e : ℂ → V 1) (z : ℂ) :
    liouville (e z) (fderiv ℝ e z (Complex.I * z)) =
      z.re * (charField e z).re + z.im * (charField e z).im := by
  rw [liou_fderiv]
  simp [charField]
  ring

private theorem charField_congr {e e' : ℂ → V 1} {z : ℂ} (h : e' =ᶠ[𝓝 z] e) :
    charField e' =ᶠ[𝓝 z] charField e := by
  filter_upwards [eventually_eventually_nhds.2 h] with w hw
  have hw' : e' =ᶠ[𝓝 w] e := hw
  unfold charField ds dt
  rw [hw'.fderiv_eq, hw'.self_of_nhds]

private theorem charDet_congr {e e' : ℂ → V 1} {z : ℂ} (h : e' =ᶠ[𝓝 z] e) : charDet e' z = charDet e z := by
  unfold charDet; rw [(charField_congr h).fderiv_eq]

private theorem charTrace_congr {e e' : ℂ → V 1} {z : ℂ} (h : e' =ᶠ[𝓝 z] e) :
    charTrace e' z = charTrace e z := by
  unfold charTrace; rw [(charField_congr h).fderiv_eq]

private theorem nice_congr {e e' : ℂ → V 1} {z : ℂ} (h : e' =ᶠ[𝓝 z] e) (hz : IsNicelyEllipticZero e z) :
    IsNicelyEllipticZero e' z := by
  refine ⟨(charField_congr h).self_of_nhds ▸ hz.1, ?_, ?_⟩
  · rw [charDet_congr h]; exact hz.2.1
  · rw [charDet_congr h, charTrace_congr h]; exact hz.2.2

/-- `e ∘ conj` -/
private noncomputable def cj (e : ℂ → V 1) (z : ℂ) : V 1 := e (Complex.conjCLE z)

private theorem cj_cj (e : ℂ → V 1) : cj (cj e) = e := by funext z; simp [cj]

private theorem cj_contDiff {e : ℂ → V 1} (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (cj e) :=
  he.comp Complex.conjCLE.contDiff

private theorem cj_fderiv (e : ℂ → V 1) (z : ℂ) :
    fderiv ℝ (cj e) z = (fderiv ℝ e (Complex.conjCLE z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
  Complex.conjCLE.comp_right_fderiv

private theorem cj_char (e : ℂ → V 1) (z : ℂ) :
    charField (cj e) z = -(Complex.conjCLE (charField e (Complex.conjCLE z))) := by
  have h1 : ds (cj e) z = ds e (Complex.conjCLE z) := by simp [ds, cj_fderiv]
  have h2 : dt (cj e) z = -dt e (Complex.conjCLE z) := by simp [dt, cj_fderiv]
  unfold charField
  rw [h1, h2]
  apply Complex.ext <;> simp [cj, liou_neg]

private theorem cj_char_fderiv (e : ℂ → V 1) (z : ℂ) :
    (fderiv ℝ (charField (cj e)) z : ℂ →ₗ[ℝ] ℂ) =
      -((Complex.conjCLE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ
        (fderiv ℝ (charField e) (Complex.conjCLE z) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
        (Complex.conjCLE.toLinearEquiv.symm : ℂ →ₗ[ℝ] ℂ)) := by
  have h : charField (cj e) =
      fun z => -(Complex.conjCLE ((charField e ∘ Complex.conjCLE) z)) := funext (cj_char e)
  rw [h]
  ext w
  · simp only [fderiv_fun_neg]
    have h1 : fderiv ℝ (fun z => Complex.conjCLE ((charField e ∘ Complex.conjCLE) z)) z =
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (charField e ∘ Complex.conjCLE) z) :=
      Complex.conjCLE.comp_fderiv
    rw [h1, Complex.conjCLE.comp_right_fderiv]
    simp only [ContinuousLinearMap.coe_coe, LinearMap.neg_apply, LinearMap.comp_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply]
    rfl

private theorem cj_trace (e : ℂ → V 1) (z : ℂ) :
    charTrace (cj e) z = -charTrace e (Complex.conjCLE z) := by
  unfold charTrace
  rw [cj_char_fderiv, map_neg, ← LinearMap.trace_conj' (R := ℝ)
    (fderiv ℝ (charField e) (Complex.conjCLE z) : ℂ →ₗ[ℝ] ℂ) Complex.conjCLE.toLinearEquiv]
  rfl

private theorem cj_det (e : ℂ → V 1) (z : ℂ) : charDet (cj e) z = charDet e (Complex.conjCLE z) := by
  unfold charDet
  rw [cj_char_fderiv, ← neg_one_smul ℝ, LinearMap.det_smul, LinearMap.det_conj,
    show Module.finrank ℝ ℂ = 2 from Complex.finrank_real_complex]
  norm_num

private theorem cj_embedded {H : V 1 → ℝ} {e : ℂ → V 1} {ρ : ℝ} (he : IsEmbeddedDisk H e ρ) :
    IsEmbeddedDisk H (cj e) ρ := by
  have hb : ∀ z ∈ ball (0 : ℂ) ρ, Complex.conjCLE z ∈ ball (0 : ℂ) ρ := by
    intro z hz; simpa using hz
  refine ⟨cj_contDiff he.1, he.2.1, fun z hz => he.2.2.1 (hb z hz), fun z hz w hw h => ?_,
    fun z hz => ?_⟩
  · exact Complex.conjCLE.injective (he.2.2.2.1 (hb z hz) (hb w hw) h)
  · rw [cj_fderiv]
    exact (he.2.2.2.2 _ (hb z hz)).comp Complex.conjCLE.injective

private theorem cj_congr {e e' : ℂ → V 1} {z : ℂ} (h : e' =ᶠ[𝓝 (Complex.conjCLE z)] e) :
    cj e' =ᶠ[𝓝 z] cj e :=
  (Complex.conjCLE.continuous.tendsto z).eventually h

/-! ### the class of disks -/

private def Morse (H : V 1 → ℝ) (C : Set (V 1)) (e : ℂ → V 1) (r : ℝ) (Z : Finset ℂ) : Prop :=
  IsSpanningDisk H C e r ∧ (Z : Set ℂ) ⊆ ball 0 1 ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z) ∧ ∀ z ∈ Z, charDet e z ≠ 0

private def NoConn (e : ℂ → V 1) : Prop :=
  ∀ σ : ℝ → ℂ, IsCharCurve e σ → Set.range σ ⊆ ball 0 1 → charField e (σ 0) ≠ 0 →
    ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1, charField e z₁ = 0 → charDet e z₁ < 0 →
      charField e z₂ = 0 → charDet e z₂ < 0 → ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂))

private def Nice (e : ℂ → V 1) (Z : Finset ℂ) : Prop := ∀ z ∈ Z, 0 < charDet e z → IsNicelyEllipticZero e z

private theorem span_congr {H : V 1 → ℝ} {C : Set (V 1)} {e e' : ℂ → V 1} {ρ r : ℝ}
    (he : IsSpanningDisk H C e ρ) (he' : IsEmbeddedDisk H e' r)
    (h : ∀ z ∉ ball (0 : ℂ) 1, e' =ᶠ[𝓝 z] e) : IsSpanningDisk H C e' r := by
  have hs : ∀ z ∈ sphere (0 : ℂ) 1, e' =ᶠ[𝓝 z] e := fun z hz => h z fun hb => by
    simp at hz hb; linarith
  refine ⟨he', ?_, fun z hz => ?_⟩
  · rw [← he.2.1]
    exact Set.image_congr fun z hz => (hs z hz).self_of_nhds
  · rw [(hs z hz).fderiv_eq, (hs z hz).self_of_nhds]
    exact he.2.2 z hz

private theorem span_sphere {H : V 1 → ℝ} {C : Set (V 1)} {e : ℂ → V 1} {ρ : ℝ}
    (he : IsSpanningDisk H C e ρ) : ∀ z ∈ sphere (0 : ℂ) 1, charField e z ≠ 0 := by
  intro z hz h0
  have := he.2.2 z hz
  rw [liou_rot, h0] at this
  simp at this

section
variable (C0 : ∀ (H : V 1 → ℝ) (e : ℂ → V 1) (r : ℝ), IsStrictlyStarShapedLevel H →
    IsEmbeddedDisk H e r → ∀ z ∈ ball (0 : ℂ) r, charField e z = 0 → charTrace e z ≠ 0)
  (C2 : ∀ (e : ℂ → V 1) (z₀ : ℂ) (W : Set ℂ) (σ : ℝ → ℂ) (τ : ℝ), ContDiff ℝ ∞ e →
    Bornology.IsBounded W → LeavesIssueFrom e z₀ W → IsCharCurve e σ → σ τ ∈ W → Tendsto σ atBot (𝓝 z₀))

include C2 in
/-- item 4 for both signs -/
private theorem nice_both (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) r) (h₀ : charField e z₀ = 0) (hdet : 0 < charDet e z₀)
    (htr : charTrace e z₀ ≠ 0) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) (hUb : Bornology.IsBounded U) :
    ∃ W ∈ 𝓝 z₀, W ⊆ U ∧ ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ W, e' =ᶠ[𝓝 z] e) ∧
      (∀ z ∈ W, charField e' z = 0 ↔ z = z₀) ∧ IsNicelyEllipticZero e' z₀ ∧
      ∀ σ τ, IsCharCurve e' σ → σ τ ∈ W → Tendsto σ atBot (𝓝 z₀) ∨ Tendsto σ atTop (𝓝 z₀) := by
  rcases lt_or_gt_of_ne htr with hneg | hpos
  · have hcc : ∀ z : ℂ, Complex.conjCLE (Complex.conjCLE z) = z := fun z => by simp
    obtain ⟨W, hW, hWU, e', h1, h2, -, h4, h5, -, h7⟩ := exists_disk_nicelyElliptic H hH (cj e) ρ
      (cj_embedded he) r hr hrρ (Complex.conjCLE z₀) (by simpa using hz₀)
      (by rw [cj_char, hcc, h₀]; simp) (by rw [cj_det, hcc]; exact hdet)
      (by rw [cj_trace, hcc]; linarith) (Complex.conjCLE ⁻¹' U)
      (Complex.conjCLE.continuous.continuousAt.preimage_mem_nhds (by rw [hcc]; exact hU))
    refine ⟨Complex.conjCLE ⁻¹' W, Complex.conjCLE.continuous.continuousAt.preimage_mem_nhds hW,
      fun z hz => by have := hWU hz; simpa [hcc] using this, cj e', cj_embedded h1, fun z hz => ?_,
      fun z hz => ?_, ⟨?_, ?_, ?_⟩, fun σ τ hσ hτ => Or.inr ?_⟩
    · have := cj_congr (h2 (Complex.conjCLE z) hz)
      rwa [cj_cj] at this
    · rw [cj_char, neg_eq_zero, map_eq_zero_iff _ Complex.conjCLE.injective, h4 _ hz]
      exact Complex.conjCLE.injective.eq_iff
    · rw [cj_char, h5.1]; simp
    · rw [cj_det]; exact h5.2.1
    · rw [cj_det, cj_trace, neg_sq]; exact h5.2.2
    · have hσ' : IsCharCurve e' (fun s => Complex.conjCLE (σ (-s))) := by
        intro s
        have d1 := (hσ (-s)).scomp s (hasDerivAt_neg' s)
        have d2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s d1
        have hv : charField e' (Complex.conjCLE (σ (-s))) =
            (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((-1 : ℝ) • charField (cj e') (σ (-s))) := by
          rw [cj_char]
          simp
        exact hv ▸ d2
      have h8 := C2 e' _ W _ (-τ) h1.1 (((Complex.conjLIE.lipschitz.isBounded_image hUb)).subset fun z hz =>
        ⟨Complex.conjCLE z, hWU hz, by simp⟩) h7 hσ' (by simpa using hτ)
      have h9 := ((Complex.conjCLE.continuous.tendsto _).comp h8).comp tendsto_neg_atTop_atBot
      rw [hcc] at h9
      refine h9.congr fun s => ?_
      simp
  · obtain ⟨W, hW, hWU, e', h1, h2, -, h4, h5, -, h7⟩ :=
      exists_disk_nicelyElliptic H hH e ρ he r hr hrρ z₀ hz₀ h₀ hdet hpos U hU
    exact ⟨W, hW, hWU, e', h1, h2, h4, h5, fun σ τ hσ hτ => Or.inl (C2 e' z₀ W σ τ h1.1 (hUb.subset hWU) h7 hσ hτ)⟩

include C0 C2 in
open Classical in
/-- make all elliptic zeros nicely elliptic -/
private theorem nice_all (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (C : Set (V 1)) (Z : Finset ℂ) :
    ∀ (n : ℕ) (e : ℂ → V 1) (r r' : ℝ), 1 < r' → r' < r → Morse H C e r Z → NoConn e →
      (Z.filter fun z => 0 < charDet e z ∧ ¬ IsNicelyEllipticZero e z).card ≤ n →
      ∃ e', Morse H C e' r' Z ∧ NoConn e' ∧ Nice e' Z := by
  intro n
  induction n with
  | zero =>
    intro e r r' h1 h2 hM hN hc
    refine ⟨e, ⟨⟨⟨hM.1.1.1, h1, hM.1.1.2.2.1.mono_left (ball_subset_ball h2.le),
      hM.1.1.2.2.2.1.mono (ball_subset_ball h2.le),
      fun z hz => hM.1.1.2.2.2.2 z (ball_subset_ball h2.le hz)⟩, hM.1.2⟩, hM.2⟩, hN, fun z hz hd => ?_⟩
    by_contra hcon
    have : z ∈ (Z.filter fun z => 0 < charDet e z ∧ ¬ IsNicelyEllipticZero e z) :=
      Finset.mem_filter.2 ⟨hz, hd, hcon⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at this
    simp at this
  | succ n ih =>
    intro e r r' h1 h2 hM hN hc
    by_cases hall : Nice e Z
    · refine ih e r r' h1 h2 hM hN ?_
      rw [Finset.filter_eq_empty_iff.2 fun z hz h => h.2 (hall z hz h.1)]
      simp
    · unfold Nice at hall
      push Not at hall
      obtain ⟨z₀, hz₀, hd, hbad⟩ := hall
      have hz₁ := hM.2.1 hz₀
      have h0 : charField e z₀ = 0 := (hM.2.2.1 z₀ (ball_subset_closedBall hz₁)).2 hz₀
      obtain ⟨W, hW, hWU, e', g1, g2, g3, g4, g5⟩ := nice_both C2 H hH e r hM.1.1 ((r' + r) / 2)
        (by linarith) (by linarith) z₀ (ball_subset_ball (by linarith) hz₁) h0 hd
        (C0 H e r hH hM.1.1 z₀ (ball_subset_ball (by linarith) hz₁) h0)
        (ball 0 1 \ ((Z.erase z₀ : Finset ℂ) : Set ℂ))
        ((isOpen_ball.sdiff (Finset.finite_toSet _).isClosed).mem_nhds ⟨hz₁, by simp⟩)
        (Metric.isBounded_ball.subset Set.diff_subset)
      have hoff : ∀ z ∈ Z, z ≠ z₀ → z ∉ W := fun z hz hne hzW =>
        (hWU hzW).2 (by simp [hne, hz])
      have hdet' : ∀ z ∈ Z, (0 < charDet e' z ↔ 0 < charDet e z) ∧ charDet e' z ≠ 0 := by
        intro z hz
        by_cases hzz : z = z₀
        · subst hzz
          exact ⟨⟨fun _ => hd, fun _ => g4.2.1⟩, g4.2.1.ne'⟩
        · rw [charDet_congr (g2 z (hoff z hz hzz))]
          exact ⟨Iff.rfl, hM.2.2.2 z hz⟩
      have hz₀W : z₀ ∈ W := mem_of_mem_nhds hW
      have hM' : Morse H C e' ((r' + r) / 2) Z := by
        refine ⟨span_congr hM.1 g1 fun z hz => g2 z fun hzW => hz (hWU hzW).1, hM.2.1,
          fun z hz => ?_, fun z hz => (hdet' z hz).2⟩
        by_cases hzW : z ∈ W
        · rw [g3 z hzW]
          constructor
          · rintro rfl; exact hz₀
          · intro hzZ
            by_contra hne
            exact hoff z hzZ hne hzW
        · rw [(charField_congr (g2 z hzW)).self_of_nhds]
          exact hM.2.2.1 z hz
      have hN' : NoConn e' := by
        intro σ hσ hσr hσ0 z₁ hz1 z₂ hz2 a1 a2 a3 a4 ⟨t1, t2⟩
        have hw : ∀ z, charField e' z = 0 → charDet e' z < 0 → z ≠ z₀ ∧ z ∉ W := by
          intro z b1 b2
          have hne : z ≠ z₀ := by rintro rfl; linarith [g4.2.1]
          exact ⟨hne, fun hzW => hne ((g3 z hzW).1 b1)⟩
        obtain ⟨n1, w1⟩ := hw z₁ a1 a2
        obtain ⟨n2, w2⟩ := hw z₂ a3 a4
        by_cases hmeet : ∃ τ, σ τ ∈ W
        · obtain ⟨τ, hτ⟩ := hmeet
          rcases g5 σ τ hσ hτ with h | h
          · exact n1 (tendsto_nhds_unique t1 h)
          · exact n2 (tendsto_nhds_unique t2 h)
        · push Not at hmeet
          have hch : ∀ z ∉ W, charField e' z = charField e z := fun z hz =>
            (charField_congr (g2 z hz)).self_of_nhds
          refine hN σ (fun τ => hch _ (hmeet τ) ▸ hσ τ) hσr (hch _ (hmeet 0) ▸ hσ0) z₁ hz1 z₂ hz2
            (hch _ w1 ▸ a1) ?_ (hch _ w2 ▸ a3) ?_ ⟨t1, t2⟩
          · rw [← charDet_congr (g2 z₁ w1)]; exact a2
          · rw [← charDet_congr (g2 z₂ w2)]; exact a4
      refine ih e' ((r' + r) / 2) r' h1 (by linarith) hM' hN' ?_
      have hlt : (Z.filter fun z => 0 < charDet e' z ∧ ¬ IsNicelyEllipticZero e' z).card <
          (Z.filter fun z => 0 < charDet e z ∧ ¬ IsNicelyEllipticZero e z).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun heq => ?_⟩)
        · obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 hz
          have hne : z ≠ z₀ := by rintro rfl; exact b3 g4
          have hc' := g2 z (hoff z b1 hne)
          exact Finset.mem_filter.2 ⟨b1, (hdet' z b1).1.1 b2, fun h => b3 (nice_congr hc' h)⟩
        · have : z₀ ∈ (Z.filter fun z => 0 < charDet e z ∧ ¬ IsNicelyEllipticZero e z) :=
            Finset.mem_filter.2 ⟨hz₀, hd, hbad⟩
          rw [← heq] at this
          exact (Finset.mem_filter.1 this).2.2 g4
      omega

end

/-- the closure of a connecting leaf -/
private theorem compact_conn {σ : ℝ → ℂ} (hc : Continuous σ) {a b : ℂ} (ha : Tendsto σ atBot (𝓝 a))
    (hb : Tendsto σ atTop (𝓝 b)) : IsCompact (insert a (insert b (Set.range σ))) := by
  have key : ∀ (f : ℝ → ℂ) (y : ℂ), Continuous f → Tendsto f atTop (𝓝 y) →
      IsCompact (insert y (Set.range fun t => f |t|)) := by
    intro f y hf hy
    refine Filter.Tendsto.isCompact_insert_range_of_cocompact ?_ (hf.comp continuous_abs)
    exact hy.comp tendsto_norm_cocompact_atTop
  have h1 := key σ b hc hb
  have h2 := key (fun t => σ (-t)) a (hc.comp continuous_neg) (ha.comp tendsto_neg_atTop_atBot)
  convert h1.union h2 using 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_range]
  constructor
  · rintro (h | h | ⟨t, rfl⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl h)
    · rcases le_total 0 t with ht | ht
      · exact Or.inl (Or.inr ⟨t, by rw [abs_of_nonneg ht]⟩)
      · exact Or.inr (Or.inr ⟨t, by rw [abs_of_nonpos ht, neg_neg]⟩)
  · rintro ((h | ⟨t, rfl⟩) | (h | ⟨t, rfl⟩))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨_, rfl⟩)

private theorem D1_glue
    (C0 : ∀ (H : V 1 → ℝ) (e : ℂ → V 1) (r : ℝ), IsStrictlyStarShapedLevel H →
      IsEmbeddedDisk H e r → ∀ z ∈ ball (0 : ℂ) r, charField e z = 0 → charTrace e z ≠ 0)
    (C1 : ∀ (H : V 1 → ℝ) (C : Set (V 1)) (e : ℂ → V 1) (r : ℝ) (Z : Finset ℂ), Morse H C e r Z →
      ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ∀ e' : ℂ → V 1, ContDiff ℝ ∞ e' →
        (∀ z ∉ ball (0 : ℂ) 1, e' =ᶠ[𝓝 z] e) →
        (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) →
        (∀ z ∈ ball (0 : ℂ) 1, charField e' z = 0 → charDet e' z ≠ 0) →
        ∃ Z' : Finset ℂ, Z'.card ≤ Z.card ∧ (Z' : Set ℂ) ⊆ ball 0 1 ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, charField e' z = 0 ↔ z ∈ Z')
    (C2 : ∀ (e : ℂ → V 1) (z₀ : ℂ) (W : Set ℂ) (σ : ℝ → ℂ) (τ : ℝ), ContDiff ℝ ∞ e →
      Bornology.IsBounded W → LeavesIssueFrom e z₀ W → IsCharCurve e σ → σ τ ∈ W → Tendsto σ atBot (𝓝 z₀))
    (C3 : ∀ (H : V 1 → ℝ) (C : Set (V 1)) (e : ℂ → V 1) (r : ℝ) (Z : Finset ℂ),
      IsStrictlyStarShapedLevel H → Morse H C e r Z →
      NoConn e → (∀ σ T, IsPeriodicLeaf e σ T → ¬ Set.range σ ⊆ ball 0 1) →
      ∑ z ∈ Z, ((SignType.sign (charDet e z) : SignType) : ℤ) = 1 →
      ∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
        ((SignType.sign (charDet e z) : SignType) : ℤ) = 1 → 1 < Z.card →
      ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, 0 < charDet e z₁ ∧ charDet e z₂ < 0 ∧
        0 < charTrace e z₁ * charTrace e z₂ ∧ ∃ σ, IsCharCurve e σ ∧ Set.range σ ⊆ ball 0 1 ∧
        ((Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨
          (Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))))
    (C6 : ∀ (e : ℂ → V 1), ContDiff ℝ ∞ e → (∀ z ∈ sphere (0 : ℂ) 1, charField e z ≠ 0) →
      (∀ z ∈ ball (0 : ℂ) 1, charField e z = 0 → charDet e z ≠ 0) →
      ∃ Z : Finset ℂ, (Z : Set ℂ) ⊆ ball 0 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z)
    (C8 : ∀ (e : ℂ → V 1) (σ : ℝ → ℂ) (τ : ℝ), ContDiff ℝ ∞ e → IsCharCurve e σ → Set.range σ ⊆ ball 0 1 →
      charField e (σ τ) = 0 → ∀ s, σ s = σ τ)
    (C7 : ∀ e : ℂ → V 1, ContDiff ℝ ∞ e → ContDiff ℝ ∞ (charField e))
    (H₀ : HryniewiczCriterion.R4 → ℝ) (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀)
    (P : HryniewiczCriterion.PeriodicOrbit H₀) (hP : P.IsPrime)
    (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1)) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ →
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₀ : ℂ),
      IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e' ρ' ∧ HasNicelyEllipticPoint e' z₀ ρ' := by
  intro H e ρ he
  have hH : IsStrictlyStarShapedLevel H := (periodicOrbit_bridge H₀).1.2 hH₀
  set C : Set (V 1) := Set.range fun τ => ofR4 (P.x τ) with hC
  have hfr : ∀ {f : ℂ → V 1} {s : ℝ}, IsSpanningDisk H C f s →
      ∀ z ∈ frontier (ball (0 : ℂ) 1), charField f z ≠ 0 := by
    intro f s hf z hz
    rw [frontier_ball _ one_ne_zero] at hz
    exact span_sphere hf z hz
  have hclos : ∀ s : ℝ, 1 < s → closure (ball (0 : ℂ) 1) ⊆ ball 0 s := fun s hs =>
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hs)
  -- normalization
  have norm : ∀ (f : ℂ → V 1) (s s' : ℝ) (Z : Finset ℂ), 1 < s' → s' < s → Morse H C f s Z →
      ∃ f' Z', Z'.card ≤ Z.card ∧ Morse H C f' s' Z' ∧ NoConn f' ∧ Nice f' Z' := by
    intro f s s' Z h1 h2 hM
    obtain ⟨k, ε, hε, hk⟩ := C1 H C f s Z hM
    obtain ⟨f₁, g1, g2, g3, g4, g5⟩ := exists_disk_nondegenerate_no_connection H hH f s hM.1.1
      ((s' + s) / 2) (by linarith) (by linarith) (ball 0 1) isOpen_ball (hclos _ (by linarith))
      (hfr hM.1) k ε hε
    obtain ⟨Z', hc, hZ1, hZ2⟩ := hk f₁ g1.1 g2 g3 g4
    obtain ⟨f', q1, q2, q3⟩ := nice_all C0 C2 H hH C Z' _ f₁ ((s' + s) / 2) s' h1 (by linarith)
      ⟨span_congr hM.1 g1 g2, hZ1, hZ2, fun z hz => g4 z (hZ1 hz)
        ((hZ2 z (ball_subset_closedBall (hZ1 hz))).2 hz)⟩ g5 le_rfl
    exact ⟨f', Z', hc, q1, q2, q3⟩
  -- induction on the number of zeros
  have main : ∀ (n : ℕ) (f : ℂ → V 1) (s : ℝ) (Z : Finset ℂ), Z.card = n → Morse H C f s Z →
      ∃ (f' : ℂ → V 1) (s' : ℝ) (z₀ : ℂ), Morse H C f' s' {z₀} ∧ Nice f' {z₀} ∧
        0 < charDet f' z₀ ∧ 0 < charTrace f' z₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro f s Z hn hM
    have hs : 1 < s := hM.1.1.2.1
    obtain ⟨f₁, Z₁, hc, hM₁, hN₁, hI₁⟩ := norm f s ((1 + s) / 2) Z (by linarith) (by linarith) hM
    have hs1 : 1 < (1 + s) / 2 := by linarith
    have hsub : (Z₁ : Set ℂ) ⊆ closedBall 0 1 := hM₁.2.1.trans ball_subset_closedBall
    have S1 : ∑ z ∈ Z₁, ((SignType.sign (charDet f₁ z) : SignType) : ℤ) = 1 :=
      sum_sign_det_eq_one (charField f₁) (C7 f₁ hM₁.1.1.1)
        (fun z hz => by rw [← liou_rot]; exact hM₁.1.2.2 z hz) Z₁ hM₁.2.2.1 hsub hM₁.2.2.2
    have S2 : ∑ z ∈ Z₁, ((SignType.sign (charTrace f₁ z) : SignType) : ℤ) *
        ((SignType.sign (charDet f₁ z) : SignType) : ℤ) = 1 := by
      have := selfLinking_eq_neg_sum_sign H₀ hH₀ P hP (-1) hsl f₁ _ hM₁.1 Z₁ hsub hM₁.2.2.1 hM₁.2.2.2
      linarith
    rcases lt_trichotomy Z₁.card 1 with h0 | h1 | h2
    · rw [Finset.card_eq_zero.1 (by omega : Z₁.card = 0)] at S1
      simp at S1
    · obtain ⟨z₀, rfl⟩ := Finset.card_eq_one.1 h1
      refine ⟨f₁, _, z₀, hM₁, hI₁, ?_⟩
      simp only [Finset.sum_singleton] at S1 S2
      have hd : 0 < charDet f₁ z₀ := by
        rcases lt_trichotomy (charDet f₁ z₀) 0 with h | h | h
        · rw [sign_neg h] at S1; norm_num at S1
        · rw [h] at S1; simp at S1
        · exact h
      refine ⟨hd, ?_⟩
      rw [sign_pos hd] at S2
      rcases lt_trichotomy (charTrace f₁ z₀) 0 with h | h | h
      · rw [sign_neg h] at S2; norm_num at S2
      · rw [h] at S2; simp at S2
      · exact h
    · obtain ⟨z₁, hz₁, z₂, hz₂, d1, d2, htr, σ, hσ, hσr, hlim⟩ := C3 H C f₁ _ Z₁ hH hM₁ hN₁
        (fun σ T hσ hr => hσ.2.1 (charField_eq_zero_of_periodic H hH f₁ _ hM₁.1.1 σ T hσ.1
          hσ.2.2.1 hσ.2.2.2 (hr.trans (ball_subset_ball hs1.le)))) S1 S2 h2
      have hne : z₁ ≠ z₂ := by rintro rfl; linarith
      have hcont : Continuous σ := continuous_iff_continuousAt.2 fun τ => (hσ τ).continuousAt
      have hAc : IsCompact (insert z₁ (insert z₂ (Set.range σ))) := by
        rcases hlim with ⟨a, b⟩ | ⟨a, b⟩
        · exact compact_conn hcont a b
        · rw [Set.insert_comm]; exact compact_conn hcont a b
      have hσZ : ∀ τ, σ τ ∉ Z₁ ∨ (σ τ = z₁ ∨ σ τ = z₂) := by
        intro τ
        refine Or.inl fun hmem => ?_
        have hk := C8 f₁ σ τ hM₁.1.1.1 hσ hσr ((hM₁.2.2.1 _ (hsub hmem)).2 hmem)
        have hconst : σ = fun _ => σ τ := funext hk
        rw [hconst] at hlim
        rcases hlim with ⟨a, b⟩ | ⟨a, b⟩
        · exact hne (tendsto_nhds_unique a tendsto_const_nhds |>.trans
            (tendsto_nhds_unique b tendsto_const_nhds).symm)
        · exact hne (tendsto_nhds_unique b tendsto_const_nhds |>.trans
            (tendsto_nhds_unique a tendsto_const_nhds).symm)
      obtain ⟨U, hU, hAU, hUc⟩ := normal_exists_closure_subset hAc.isClosed
        (isOpen_ball.sdiff (((Z₁.erase z₁).erase z₂).finite_toSet.isClosed) :
          IsOpen (ball (0 : ℂ) 1 \ (((Z₁.erase z₁).erase z₂ : Finset ℂ) : Set ℂ))) (by
            rintro z (rfl | rfl | ⟨τ, rfl⟩)
            · exact ⟨hM₁.2.1 hz₁, by simp⟩
            · exact ⟨hM₁.2.1 hz₂, by simp⟩
            · refine ⟨hσr ⟨τ, rfl⟩, fun hmem => ?_⟩
              simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff, Finset.mem_coe] at hmem
              rcases hσZ τ with h | h | h
              · exact h hmem.1.1
              · exact hmem.1.2 h
              · exact hmem.2 h)
      have hUb : closure U ⊆ ball 0 1 := fun z hz => (hUc hz).1
      obtain ⟨f₂, p1, p2, p3⟩ := exists_disk_cancel_zeros H hH f₁ _ hM₁.1.1 ((1 + (1 + s) / 2) / 2)
        (by linarith) (by linarith) U hU (hUb.trans (ball_subset_ball (by linarith))) z₁ z₂
        (hAU (by simp)) (hAU (by simp)) (hI₁ z₁ hz₁ d1)
        ((hM₁.2.2.1 z₂ (hsub hz₂)).2 hz₂) d2 htr σ hσ
        (fun z hz => hAU (by simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr hz))) hlim
      have hZin : ∀ z ∈ U, z ∈ Z₁ → z = z₁ ∨ z = z₂ := by
        intro z hzU hzZ
        by_contra hcon
        push Not at hcon
        exact (hUc (subset_closure hzU)).2 (by simp [hcon.1, hcon.2, hzZ])
      have hM₂ : Morse H C f₂ ((1 + (1 + s) / 2) / 2) ((Z₁.erase z₁).erase z₂) := by
        refine ⟨span_congr hM₁.1 p1 fun z hz => p2 z fun hzU => hz (hUb (subset_closure hzU)),
          fun z hz => hM₁.2.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)),
          fun z hz => ?_, fun z hz => ?_⟩
        · by_cases hzU : z ∈ U
          · rw [p3 z hzU, hM₁.2.2.1 z hz]
            simp only [Finset.mem_erase]
            tauto
          · rw [(charField_congr (p2 z hzU)).self_of_nhds, hM₁.2.2.1 z hz]
            simp only [Finset.mem_erase]
            constructor
            · intro h
              refine ⟨?_, ?_, h⟩
              · rintro rfl; exact hzU (hAU (by simp))
              · rintro rfl; exact hzU (hAU (by simp))
            · exact fun h => h.2.2
        · have hzZ : z ∈ Z₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
          have hzU : z ∉ U := fun hzU => by
            simp only [Finset.mem_erase] at hz
            rcases hZin z hzU hzZ with h | h
            · exact hz.2.1 h
            · exact hz.1 h
          rw [charDet_congr (p2 z hzU)]
          exact hM₁.2.2.2 z hzZ
      refine ih _ ?_ f₂ _ _ rfl hM₂
      have := Finset.card_erase_lt_of_mem hz₁
      have := Finset.card_erase_le (s := Z₁.erase z₁) (a := z₂)
      omega
  -- start
  have hρ : 1 < ρ := he.1.2.1
  obtain ⟨e₁, g1, g2, -, g4, -⟩ := exists_disk_nondegenerate_no_connection H hH e ρ he.1
    ((1 + ρ) / 2) (by linarith) (by linarith) (ball 0 1) isOpen_ball (hclos _ (by linarith))
    (hfr he) 0 1 one_pos
  have he₁ := span_congr he g1 g2
  obtain ⟨Z, hZ1, hZ2⟩ := C6 e₁ g1.1 (span_sphere he₁) g4
  obtain ⟨f, s, z₀, hM, hI, hd, ht⟩ := main _ e₁ _ Z rfl ⟨he₁, hZ1, hZ2, fun z hz => g4 z (hZ1 hz)
    ((hZ2 z (ball_subset_closedBall (hZ1 hz))).2 hz)⟩
  have hs : 1 < s := hM.1.1.2.1
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := hM.2.1 (by simp)
  -- no zero slightly beyond the circle
  obtain ⟨s', k1, k2, k3⟩ : ∃ s', 1 < s' ∧ s' < s ∧ ∀ z ∈ ball (0 : ℂ) s', 1 ≤ ‖z‖ → charField f z ≠ 0 := by
    let B : Set ℂ := {z | charField f z = 0} ∩ (closedBall 0 ((1 + s) / 2) ∩ {z | 1 ≤ ‖z‖})
    have hB : IsCompact B := ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)).inter_left
      (isClosed_eq (C7 f hM.1.1.1).continuous continuous_const)
    rcases B.eq_empty_or_nonempty with hBe | hBn
    · refine ⟨(1 + s) / 2, by linarith, by linarith, fun z hz h1 h0 => ?_⟩
      have : z ∈ B := ⟨h0, ball_subset_closedBall hz, h1⟩
      rw [hBe] at this
      exact this
    · obtain ⟨b, hb, hmin⟩ := hB.exists_isMinOn hBn continuous_norm.continuousOn
      have hb1 : 1 < ‖b‖ := lt_of_le_of_ne hb.2.2 fun h =>
        span_sphere hM.1 b (by simp [← h]) hb.1
      refine ⟨min ‖b‖ ((1 + s) / 2), lt_min hb1 (by linarith),
        (min_le_right _ _).trans_lt (by linarith), fun z hz h1 h0 => ?_⟩
      have hzn : ‖z‖ < min ‖b‖ ((1 + s) / 2) := by simpa using hz
      have hzB : z ∈ B := ⟨h0, by simpa using (hzn.trans_le (min_le_right _ _)).le, h1⟩
      exact absurd (hmin hzB) (not_le.2 (hzn.trans_le (min_le_left _ _)))
  refine ⟨f, s', z₀, ⟨⟨hM.1.1.1, k1, hM.1.1.2.2.1.mono_left (ball_subset_ball k2.le),
    hM.1.1.2.2.2.1.mono (ball_subset_ball k2.le),
    fun z hz => hM.1.1.2.2.2.2 z (ball_subset_ball k2.le hz)⟩, hM.1.2⟩, hz₀, fun z hz => ?_, ?_⟩
  · by_cases h1 : ‖z‖ < 1
    · rw [hM.2.2.1 z (by simpa using h1.le)]
      simp
    · refine ⟨fun h0 => absurd h0 (k3 z hz (not_lt.1 h1)), ?_⟩
      rintro rfl
      exact absurd (by simpa using hz₀) h1
  · -- the eigenvalues
    obtain ⟨-, n1, n2⟩ := hI z₀ (by simp) hd
    have hD : 0 ≤ charTrace f z₀ ^ 2 - 4 * charDet f z₀ := by linarith
    have hq := Real.sq_sqrt hD
    have hq0 := Real.sqrt_nonneg (charTrace f z₀ ^ 2 - 4 * charDet f z₀)
    set q := Real.sqrt (charTrace f z₀ ^ 2 - 4 * charDet f z₀)
    have hlt : q < charTrace f z₀ := by nlinarith
    refine ⟨(charTrace f z₀ + q) / 2, (charTrace f z₀ - q) / 2, by linarith, by linarith, ?_, ?_⟩
    · change charTrace f z₀ = _
      ring
    · change charDet f z₀ = _
      nlinarith

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem stg_trace (H : V 1 → ℝ) (e : ℂ → V 1) (r : ℝ) (hH : IsStrictlyStarShapedLevel H)
    (he : IsEmbeddedDisk H e r) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) (h0 : charField e z = 0) : charTrace e z ≠ 0 := by
  have h : charTrace e z = omega0 (ds e z) (dt e z) := by
    rw [← charField_div_eq_omega0 e he.1, charTrace, LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [h]
  exact omega0_ds_dt_ne_zero_of_charField_eq_zero H hH e r he z hz h0

private theorem stg_inj {A : ℂ →L[ℝ] ℂ} (hd : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≠ 0) : LinearMap.ker (A : ℂ →ₗ[ℝ] ℂ) = ⊥ :=
  (LinearMap.isUnit_iff_ker_eq_bot _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))

/-- finitely many nondegenerate zeros -/
private theorem stg_fin (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (hs : ∀ z ∈ sphere (0 : ℂ) 1, charField e z ≠ 0)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, charField e z = 0 → charDet e z ≠ 0) :
    ∃ Z : Finset ℂ, (Z : Set ℂ) ⊆ ball 0 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z := by
  have hX := contDiff_charField e he
  have hb : ∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 → z ∈ ball (0 : ℂ) 1 := fun z hz h0 => by
    rw [← ball_union_sphere] at hz
    exact hz.resolve_right fun h => hs z h h0
  have hfin : {z | z ∈ closedBall (0 : ℂ) 1 ∧ charField e z = 0}.Finite := by
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall (0 : ℂ) 1) fun z hz => hz.1
    have hx0 : charField e x = 0 :=
      ((isClosed_singleton (x := (0 : ℂ))).preimage hX.continuous).closure_subset
        (closure_mono (fun z hz => hz.2) hacc.clusterPt.mem_closure)
    have h2 : ∀ᶠ w in 𝓝[≠] x, charField e w ≠ charField e x := by
      obtain ⟨C, hC⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ (charField e) x : ℂ →ₗ[ℝ] ℂ) (stg_inj (hd x (hb x hx hx0) hx0))
      exact (hX.differentiable (by simp) x).hasFDerivAt.eventually_ne ⟨C, hC.2⟩
    rw [accPt_iff_frequently] at hacc
    rw [eventually_nhdsWithin_iff] at h2
    obtain ⟨w, ⟨h3, h4⟩, h5⟩ := (hacc.and_eventually h2).exists
    exact h5 h3 (h4.2.trans hx0.symm)
  refine ⟨hfin.toFinset, fun z hz => ?_, fun z hz => ?_⟩
  · have := hfin.mem_toFinset.1 hz; exact hb z this.1 this.2
  · rw [hfin.mem_toFinset]; exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

private theorem stg_stab (H : V 1 → ℝ) (C : Set (V 1)) (e : ℂ → V 1) (r : ℝ) (Z : Finset ℂ) (hM : Morse H C e r Z) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ∀ e' : ℂ → V 1, ContDiff ℝ ∞ e' →
      (∀ z ∉ ball (0 : ℂ) 1, e' =ᶠ[𝓝 z] e) →
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) →
      (∀ z ∈ ball (0 : ℂ) 1, charField e' z = 0 → charDet e' z ≠ 0) →
      ∃ Z' : Finset ℂ, Z'.card ≤ Z.card ∧ (Z' : Set ℂ) ⊆ ball 0 1 ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, charField e' z = 0 ↔ z ∈ Z' := by
  obtain ⟨hsp, hZb, hZ, hdet⟩ := hM
  have he := hsp.1.1
  have hbc : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨η, hη, H1⟩ := exists_pos_encard_zeros_le_of_norm_sub_le (charField e) ((contDiff_charField e he).of_le (by simp))
    (ball 0 1) isOpen_ball (by rw [hcl]; exact isCompact_closedBall _ _)
    (by rw [frontier_ball _ one_ne_zero]; exact span_sphere hsp) fun z hz h0 => hdet z ((hZ z (hbc hz)).1 h0)
  obtain ⟨ε, hε, H2⟩ := exists_pos_norm_charField_sub_le e he (closedBall 0 1) (isCompact_closedBall _ _) η hη
  refine ⟨2, ε, hε, fun e' he' hoff hsm hnd => ?_⟩
  have hs' : ∀ z ∈ sphere (0 : ℂ) 1, charField e' z ≠ 0 := fun z hz => by
    rw [(charField_congr (hoff z fun h => by simp at hz h; linarith)).self_of_nhds]
    exact span_sphere hsp z hz
  obtain ⟨Z', hZ'b, hZ'⟩ := stg_fin e' he' hs' hnd
  refine ⟨Z', ?_, hZ'b, hZ'⟩
  have h3 := H2 e' he' fun m hm z _ => hsm m hm z
  have h4 := H1 (charField e') ((contDiff_charField e' he').of_le (by simp)) (by rw [hcl]; exact fun z hz => (h3 z hz).1)
    (by rw [hcl]; exact fun z hz => (h3 z hz).2)
  have h5 : ∀ (f : ℂ → V 1) (S : Finset ℂ), (S : Set ℂ) ⊆ ball 0 1 → (∀ z ∈ closedBall (0 : ℂ) 1, charField f z = 0 ↔ z ∈ S) →
      {z | z ∈ ball (0 : ℂ) 1 ∧ charField f z = 0} = (S : Set ℂ) := fun f S h1 h2 => by
    ext z
    exact ⟨fun h => (h2 z (hbc h.1)).1 h.2, fun h => ⟨h1 h, (h2 z (hbc (h1 h))).2 h⟩⟩
  rw [h5 e' Z' hZ'b hZ', h5 e Z hZb hZ, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at h4
  exact_mod_cast h4

private theorem exists_spanningDisk_one_nicelyElliptic_aux (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1)) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ →
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₀ : ℂ),
      IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e' ρ' ∧ HasNicelyEllipticPoint e' z₀ ρ' := by
  refine D1_glue stg_trace stg_stab tendsto_atBot_of_leavesIssueFrom ?_ stg_fin eq_of_charField_eq_zero contDiff_charField H₀ hH₀ P hP hsl
  intro H C e r Z hH hM hN hper _ hsum hcard
  obtain ⟨hsp, hZb, hZ, hdet⟩ := hM
  have hr : 1 < r := hsp.1.2.1
  have hz0 : ∀ z ∈ Z, charField e z = 0 := fun z hz => (hZ z (ball_subset_closedBall (hZb hz))).2 hz
  exact exists_integralCurve_elliptic_saddle_same_sign (charField e) (contDiff_charField e hsp.1.1)
    (fun z hz => by rw [← liou_rot]; exact hsp.2.2 z hz) Z hZb hZ hdet
    (fun z hz => stg_trace H e r hH hsp.1 z (ball_subset_ball hr.le (hZb hz)) (hz0 z hz))
    (fun σ h1 h2 h3 a ha b hb h4 h5 => hN σ h1 h2 h3 a (hZb ha) b (hZb hb) (hz0 a ha) h4 (hz0 b hb) h5)
    (fun σ h1 h2 h3 T hT h4 => hper σ T ⟨hT, h3, h1, h4⟩ h2) hsum hcard

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1)) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ →
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₀ : ℂ),
      IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e' ρ' ∧ HasNicelyEllipticPoint e' z₀ ρ' :=
  exists_spanningDisk_one_nicelyElliptic_aux H₀ hH₀ P hP hsl

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight sphere II), Theorem 3.1; Hryniewicz (2014), Theorem 3.1. Let `P` be a
prime periodic orbit of self-linking number `-1` whose image has a spanning disk. Then its image has a spanning disk
whose characteristic field has exactly one zero, positive and nicely elliptic. -/
theorem exists_spanningDisk_one_nicelyElliptic (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1)) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ →
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₀ : ℂ),
      IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e' ρ' ∧ HasNicelyEllipticPoint e' z₀ ρ' := by
  first
  | exact _root_.solution H₀ hH₀ P hP hsl
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
