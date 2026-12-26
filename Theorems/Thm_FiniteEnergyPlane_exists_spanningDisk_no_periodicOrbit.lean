import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Definitions.Def_FiniteEnergyPlane_OpenBook
import Theorems.Thm_FiniteEnergyPlane_countable_setOf_range_reebOrbit
import Theorems.Thm_FiniteEnergyPlane_eventually_diskArea_lt_of_tendsto_fderiv
import Theorems.Thm_FiniteEnergyPlane_exists_family_embeddedDisk_disjoint
import Theorems.Thm_FiniteEnergyPlane_notMem_range_reebOrbit_of_reeb_notMem_range_fderiv
import Theorems.Thm_FiniteEnergyPlane_IsReebTrajectory_apply_not_mem_range_of_apply_zero
import Theorems.Thm_FiniteEnergyPlane_omega0_fderiv_eq_zero_of_reeb_mem_range
import Theorems.Thm_FiniteEnergyPlane_omega0_ds_dt_ne_zero_of_charField_eq_zero

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem npo_ot'm (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold omega0 dot
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem npo_omega_cont' : Continuous (fun p : V 1 × V 1 => omega0 p.1 p.2) := by
  simp only [npo_ot'm]
  fun_prop

private theorem npo_ot' {ι : Type*} {l : Filter ι} {u v : ι → V 1} {u₀ v₀ : V 1}
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun p => omega0 (u p) (v p)) l (𝓝 (omega0 u₀ v₀)) := by
  have a := tendsto_pi_nhds.1 hu
  have b := tendsto_pi_nhds.1 hv
  simp only [npo_ot'm]
  exact ((((a 0).mul (b 1)).sub ((a 1).mul (b 0))).add ((a 2).mul (b 3))).sub ((a 3).mul (b 2))

private theorem npo_ap' {ι : Type*} {l : Filter ι} {L : ι → ℂ →L[ℝ] V 1} {L₀ : ℂ →L[ℝ] V 1}
    (h : Tendsto L l (𝓝 L₀)) (v : ℂ) : Tendsto (fun p => L p v) l (𝓝 (L₀ v)) :=
  ((ContinuousLinearMap.apply ℝ (V 1) v).continuous.tendsto L₀).comp h

private theorem npo_range_subset {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (τ₀ : ℝ) (h : Q.x τ₀ ∈ Set.range P.x) : Set.range Q.x ⊆ Set.range P.x := by
  rintro _ ⟨τ, rfl⟩
  by_contra hne
  have hy : IsReebTrajectory H fun s => Q.x (s + τ) :=
    ⟨fun t => Q.mem _, fun t => (Q.hasDerivAt (t + τ)).comp_add_const t τ⟩
  have := IsReebTrajectory.apply_not_mem_range_of_apply_zero hH P hy (by simpa using hne) (τ₀ - τ)
  exact this (by simpa using h)

private theorem npo_range_eq {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (τ₀ : ℝ) (h : Q.x τ₀ ∈ Set.range P.x) : Set.range Q.x = Set.range P.x := by
  refine (npo_range_subset hH P Q τ₀ h).antisymm ?_
  obtain ⟨τ, hτ⟩ := h
  exact npo_range_subset hH Q P τ ⟨τ₀, hτ.symm⟩

private theorem npo_joint {E : ℝ → ℂ → V 1} {z : ℂ}
    (h : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => E p.1 p.2) (0, z)) :
    Tendsto (fun q : ℝ × ℂ => fderiv ℝ (E q.1) q.2) (𝓝 (0, z)) (𝓝 (fderiv ℝ (E 0) z)) := by
  have hev : ∀ᶠ q in 𝓝 ((0, z) : ℝ × ℂ), fderiv ℝ (E q.1) q.2 =
      (fderiv ℝ (fun p : ℝ × ℂ => E p.1 p.2) q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) := by
    filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp)] with q hq
    have h1 : HasFDerivAt (fun w : ℂ => ((q.1, w) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) q.2 :=
      hasFDerivAt_prodMk_right q.1 q.2
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp q.2 h1).fderiv
  have hc : ContinuousAt (fun q : ℝ × ℂ => (fderiv ℝ (fun p : ℝ × ℂ => E p.1 p.2) q).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ)) (0, z) :=
    ((h.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
  have h2 := hc.tendsto
  rw [← hev.self_of_nhds] at h2
  exact h2.congr' (hev.mono fun q hq => hq.symm)

private theorem npo_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (C : ℝ) (hQ : ∀ Q : ReebOrbit H, Q.IsNondegenerate)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hC : diskArea e < ENNReal.ofReal C)
    (hR : ∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₁ : ℂ), IsSpanningDisk H (Set.range P.x) e' ρ' ∧
      HasNicelyEllipticPoint e' z₁ ρ' ∧ diskArea e' < ENNReal.ofReal C ∧
      (∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e' z) ∉ Set.range (fderiv ℝ e' z)) ∧
      ∀ Q : ReebOrbit H, Set.range Q.x ⊆ e' '' closedBall 0 1 → Set.range Q.x = Set.range P.x := by
  obtain ⟨hemb, hbd, hpos⟩ := he
  obtain ⟨hz1, hzero, hell⟩ := hz₀
  obtain ⟨δ, hδ, hR⟩ := hR
  have hρ : 1 < ρ := hemb.2.1
  have heC := hemb.1
  have hDe : Continuous (fderiv ℝ e) := heC.continuous_fderiv (by simp)
  obtain ⟨r, hr, hrρ⟩ := exists_between hρ
  have hsub : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  -- the Reeb field is transverse to `e` near `z₀`
  obtain ⟨r₀, hr₀, hT₀⟩ : ∃ r₀ > 0, ∀ z, ‖z - z₀‖ ≤ r₀ → ‖z‖ < 1 →
      reeb H (e z) ∉ Set.range (fderiv ℝ e z) := by
    have hz0ρ : z₀ ∈ ball (0 : ℂ) ρ := ball_subset_ball hρ.le hz1
    have h0 := omega0_ds_dt_ne_zero_of_charField_eq_zero H hH e ρ hemb z₀ hz0ρ
      ((hzero z₀ hz0ρ).2 rfl)
    have hc : Continuous fun z => omega0 (ds e z) (dt e z) :=
      npo_omega_cont'.comp ((hDe.clm_apply continuous_const).prodMk (hDe.clm_apply continuous_const))
    obtain ⟨a, ha, hab⟩ := Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually_ne h0)
    refine ⟨a / 2, half_pos ha, fun z hz hz1' hmem => hab z ?_ ?_⟩
    · rw [mem_ball, dist_eq_norm]; linarith
    · refine omega0_fderiv_eq_zero_of_reeb_mem_range H hH e z (heC.differentiable (by simp) z) ?_
        hmem 1 Complex.I
      have : z ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
      filter_upwards [isOpen_ball.mem_nhds this] with w hw using hemb.2.2.1 hw
  -- the function `h`
  let U : Set ℂ := {z | ‖z‖ < 1 - δ / 2 ∧ r₀ < ‖z - z₀‖}
  have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨h, hhU, hhC, hh01⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  have hts : tsupport h ⊆ {z | ‖z‖ ≤ 1 - δ / 2 ∧ r₀ ≤ ‖z - z₀‖} := by
    refine closure_minimal ?_ ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
    rw [hhU]
    exact fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hsupp : tsupport h ⊆ ball 0 r := fun z hz => by
    have := (hts hz).1
    rw [mem_ball_zero_iff]; linarith
  have hdh : ∀ z, h z = 0 → fderiv ℝ h z = 0 := fun z hz =>
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun w => by rw [hz]; exact (hh01 ⟨w, rfl⟩).1)
  have hh0 : ∀ z, 1 - δ / 2 ≤ ‖z‖ ∨ ‖z - z₀‖ ≤ r₀ → h z = 0 := by
    intro z hz
    by_contra hne
    have : z ∈ U := hhU ▸ (Function.mem_support.2 hne)
    rcases hz with hz | hz
    · exact absurd this.1 (not_lt.2 hz)
    · exact absurd this.2 (not_lt.2 hz)
  have hhR : ∀ z, h z = 0 → ‖z‖ < 1 → reeb H (e z) ∉ Set.range (fderiv ℝ e z) := by
    intro z hz hz1'
    have : z ∉ U := by rw [← hhU]; simpa using hz
    by_cases h1 : ‖z‖ < 1 - δ / 2
    · exact hT₀ z (not_lt.1 fun h2 => this ⟨h1, h2⟩) hz1'
    · exact hR z (by linarith [not_lt.1 h1]) hz1'
  obtain ⟨E, hE0, hEe, hEd, hEj, hEemb, hEdis⟩ :=
    exists_family_embeddedDisk_disjoint H hH e ρ hemb r hr hrρ h hhC hsupp
  have hEd' : ∀ t z, h z = 0 → fderiv ℝ (E t) z = fderiv ℝ e z := fun t z hz =>
    hEd t z hz (hdh z hz)
  have hEchar : ∀ t z, h z = 0 → charField (E t) z = charField e z := fun t z hz => by
    unfold charField ds dt; rw [hEe t z hz, hEd' t z hz]
  -- small parameters
  have hj : ∀ z, Tendsto (fun q : ℝ × ℂ => fderiv ℝ (E q.1) q.2) (𝓝 (0, z))
      (𝓝 (fderiv ℝ (E 0) z)) := fun z => npo_joint (hEj z)
  have harea : ∀ᶠ t in 𝓝 (0 : ℝ), diskArea (E t) < ENNReal.ofReal C :=
    eventually_diskArea_lt_of_tendsto_fderiv E 0 (by rw [hE0]; exact heC.of_le (by simp))
      (fun z _ => hj z) _ (by rw [hE0]; exact hC)
  have hchar : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ tsupport h, charField (E t) z ≠ 0 := by
    have hK : IsCompact (tsupport h) := (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      (isClosed_tsupport h) (hsupp.trans ball_subset_closedBall)
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hne : charField (E 0) z ≠ 0 := by
      rw [hE0]
      intro h0
      have h1 := (hzero z (hsub (hsupp hz))).1 h0
      have h2 := (hts hz).2
      rw [h1, sub_self, norm_zero] at h2
      linarith
    have hv : ContinuousAt (fun q : ℝ × ℂ => E q.1 q.2) (0, z) := (hEj z).continuousAt
    have hl : ∀ v : ℂ, Tendsto (fun q : ℝ × ℂ => liouville (E q.1 q.2) (fderiv ℝ (E q.1) q.2 v))
        (𝓝 (0, z)) (𝓝 (liouville (E 0 z) (fderiv ℝ (E 0) z v))) := fun v =>
      (npo_ot' hv.tendsto (npo_ap' (hj z) v)).div_const 2
    by_contra hcon
    have hfr : ∃ᶠ q in 𝓝 ((0, z) : ℝ × ℂ), charField (E q.1) q.2 = 0 := hcon
    refine hne (Complex.ext ?_ ?_)
    · refine isClosed_singleton.mem_of_frequently_of_tendsto (hfr.mono fun q hq => ?_) (hl Complex.I)
      exact congrArg Complex.re hq
    · change -liouville (E 0 z) (fderiv ℝ (E 0) z 1) = 0
      rw [neg_eq_zero]
      refine isClosed_singleton.mem_of_frequently_of_tendsto (hfr.mono fun q hq => ?_) (hl 1)
      exact neg_eq_zero.1 (congrArg Complex.im hq)
  rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, nhds_prod_eq] at hEdis
  obtain ⟨S, hS, hSd⟩ := Filter.mem_prod_self_iff.1 hEdis
  have hG : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ S ∧ IsEmbeddedDisk H (E t) r ∧
      diskArea (E t) < ENNReal.ofReal C ∧ ∀ z ∈ tsupport h, charField (E t) z ≠ 0 :=
    (eventually_mem_set.2 hS).and (hEemb.and (harea.and hchar))
  have hcb : closedBall (0 : ℂ) 1 ⊆ ball 0 r := closedBall_subset_ball hr
  -- an orbit other than `P` lies in at most one of the disks
  have hone : ∀ Q : ReebOrbit H, Set.range Q.x ≠ Set.range P.x → ∀ t ∈ S, ∀ s ∈ S,
      IsEmbeddedDisk H (E t) r → Set.range Q.x ⊆ E t '' closedBall 0 1 →
      Set.range Q.x ⊆ E s '' closedBall 0 1 → t = s := by
    intro Q hne t ht s hs hEt hQt hQs
    obtain ⟨z, hz, hzq⟩ := hQt ⟨0, rfl⟩
    obtain ⟨w, hw, hwq⟩ := hQs ⟨0, rfl⟩
    obtain ⟨-, h1 | h1⟩ :=
      hSd (Set.mk_mem_prod ht hs) z (hcb hz) w (hcb hw) (hzq.trans hwq.symm)
    · exfalso
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h2 | h2
      · refine notMem_range_reebOrbit_of_reeb_notMem_range_fderiv H hH (E t) r hEt Q hQt z hz ?_
          ⟨0, hzq.symm⟩
        rw [hEe t z h1, hEd' t z h1]
        exact hhR z h1 h2
      · refine hne (npo_range_eq hH P Q 0 ?_)
        rw [← hzq, hEe t z h1, ← hbd]
        exact ⟨z, mem_sphere_zero_iff_norm.2 h2, rfl⟩
    · exact h1
  let bad : Set ℝ := ⋃ A ∈ {A : Set (V 1) | ∃ Q : ReebOrbit H, Set.range Q.x = A},
    {t | A ≠ Set.range P.x ∧ t ∈ S ∧ IsEmbeddedDisk H (E t) r ∧ A ⊆ E t '' closedBall 0 1}
  have hbad : bad.Countable := by
    refine (countable_setOf_range_reebOrbit H hH hQ).biUnion fun A hA => Set.Subsingleton.countable ?_
    obtain ⟨Q, rfl⟩ := hA
    rintro t ⟨h1, h2, h3, h4⟩ s ⟨-, h6, -, h8⟩
    exact hone Q h1 t h2 s h6 h3 h4 h8
  obtain ⟨t, htb, htS, htE, htA, htc⟩ := (hbad.dense_compl ℝ).inter_nhds_nonempty hG
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0 := fun z hz =>
    hh0 z (Or.inl (by rw [mem_sphere_zero_iff_norm.1 hz]; linarith))
  have hz00 : h z₀ = 0 := hh0 z₀ (Or.inr (by simpa using hr₀.le))
  refine ⟨E t, r, z₀, ⟨htE, ?_, ?_⟩, ⟨hz1, ?_, ?_⟩, htA, ⟨δ / 2, half_pos hδ, ?_⟩, ?_⟩
  · rw [← hbd]
    exact Set.image_congr fun z hz => hEe t z (hsph z hz)
  · intro z hz
    rw [hEe t z (hsph z hz), hEd' t z (hsph z hz)]
    exact hpos z hz
  · intro z hz
    by_cases h1 : h z = 0
    · rw [hEchar t z h1]; exact hzero z (hsub hz)
    · refine iff_of_false (htc z (subset_tsupport h h1)) ?_
      rintro rfl
      exact h1 hz00
  · have h1 : charField (E t) =ᶠ[𝓝 z₀] charField e := by
      filter_upwards [ball_mem_nhds z₀ hr₀] with w hw
      exact hEchar t w (hh0 w (Or.inr (by rw [mem_ball, dist_eq_norm] at hw; exact hw.le)))
    rw [h1.fderiv_eq]
    exact hell
  · intro z hz hz1'
    have h1 := hh0 z (Or.inl hz.le)
    rw [hEe t z h1, hEd' t z h1]
    exact hhR z h1 hz1'
  · intro Q hQt
    by_contra hne
    exact htb (Set.mem_biUnion (x := Set.range Q.x) ⟨Q, rfl⟩ ⟨hne, htS, htE, hQt⟩)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (C : ℝ) (hQ : ∀ Q : ReebOrbit H, Q.IsNondegenerate)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hC : diskArea e < ENNReal.ofReal C)
    (hR : ∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₁ : ℂ), IsSpanningDisk H (Set.range P.x) e' ρ' ∧
      HasNicelyEllipticPoint e' z₁ ρ' ∧ diskArea e' < ENNReal.ofReal C ∧
      (∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e' z) ∉ Set.range (fderiv ℝ e' z)) ∧
      ∀ Q : ReebOrbit H, Set.range Q.x ⊆ e' '' closedBall 0 1 → Set.range Q.x = Set.range P.x :=
  npo_main H hH P C hQ e ρ he z₀ hz₀ hC hR

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2012), § 5.2; Hryniewicz (2014), Lemma 3.3 (the last assertion), at a fixed contact form. Let `P` be a
periodic Reeb orbit with a spanning disk of area less than `C` whose characteristic field has exactly one
zero, positive and nicely elliptic, and to which the Reeb field is not tangent near the unit circle, inside the open disk.
If every periodic Reeb orbit is nondegenerate, there is such a spanning disk that contains no periodic
orbit other than `x(ℝ)`. -/
theorem exists_spanningDisk_no_periodicOrbit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (C : ℝ) (hQ : ∀ Q : ReebOrbit H, Q.IsNondegenerate)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hC : diskArea e < ENNReal.ofReal C)
    (hR : ∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₁ : ℂ), IsSpanningDisk H (Set.range P.x) e' ρ' ∧
      HasNicelyEllipticPoint e' z₁ ρ' ∧ diskArea e' < ENNReal.ofReal C ∧
      (∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e' z) ∉ Set.range (fderiv ℝ e' z)) ∧
      ∀ Q : ReebOrbit H, Set.range Q.x ⊆ e' '' closedBall 0 1 → Set.range Q.x = Set.range P.x := by
  first
  | exact _root_.solution H hH P C hQ e ρ he z₀ hz₀ hC hR
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
