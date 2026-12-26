import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_HryniewiczCriterion_exists_nondegenerate_approx_fixing_orbits
import Theorems.Thm_HryniewiczCriterion_czIndex_ge_three_of_bounded_action_approx
import Theorems.Thm_HryniewiczCriterion_links_nontrivially_of_unknotted_selfLinking
import Theorems.Thm_HryniewiczCriterion_isDiskLikeGlobalSectionMap_of_transverse_open_book
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_isNondegenerate_bridge
import Theorems.Thm_FiniteEnergyPlane_integral_liouvilleForm_eq
import Theorems.Thm_FiniteEnergyPlane_exists_isPrime_reebOrbit
import Theorems.Thm_FiniteEnergyPlane_exists_period_lower_bound
import Theorems.Thm_FiniteEnergyPlane_exists_pos_lt_period_gap
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_tendsto_scaleToS_of_tendsto
import Theorems.Thm_FiniteEnergyPlane_isSeqCompact_embeddedFastPlaneSet
import Theorems.Thm_FiniteEnergyPlane_exists_fastPlane_of_isUnknotted_of_selfLinking
import Theorems.Thm_FiniteEnergyPlane_exists_mem_embeddedFastPlaneSet_of_isEmbeddedPlane
import Theorems.Thm_FiniteEnergyPlane_exists_planeOpenBook_of_isSeqCompact
import Theorems.Thm_FiniteEnergyPlane_exists_even_isCompatibleXiStructure_tendsto
import Theorems.Thm_FiniteEnergyPlane_even_level_symmetry
import Theorems.Thm_FiniteEnergyPlane_exists_reebFlow
import Theorems.Thm_FiniteEnergyPlane_exists_antipodal_global_section_with_standard_collar
import Theorems.Thm_FiniteEnergyPlane_exists_transverse_disk_openBook_with_phase_of_global_section
import Theorems.Thm_FiniteEnergyPlane_exists_embedded_fastPlane_of_isCompatibleXiStructure
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendsto_embeddedFastPlane_of_tendsto

section




namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Two points of the level on the same ray agree. -/
private theorem apd_eq_of_smul {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {p q : V 1} {r : ℝ} (hr : 0 < r)
    (hp : H p = 1) (hq : H q = 1) (h : q = r • p) : q = p := by
  have h1 := proj_smul_eq_of_mem_energySurface H hH p hp r hr
  have h2 := proj_smul_eq_of_mem_energySurface H hH q hq 1 one_pos
  rw [one_smul] at h2
  rw [← h2, h, h1]

private theorem apd_ne_zero {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {p : V 1} (hp : H p = 1) : p ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hp
  simp at this

private theorem apd_curve {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p v : E}
    (hf : DifferentiableAt ℝ f p) {γ : ℝ → E} {a : ℝ} (hγ : HasDerivAt γ v a) (h0 : γ a = p) : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f p v) a := by
  subst h0; exact HasFDerivAt.comp_hasDerivAt a hf.hasFDerivAt hγ

private structure ApdRF (H : V 1 → ℝ) (Φ : ℝ → V 1 → V 1) : Prop where
  sm : ContDiff ℝ ∞ (fun p : ℝ × V 1 => Φ p.1 p.2)
  zero : ∀ x, Φ 0 x = x
  grp : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  dinj : ∀ t x, Function.Injective (fderiv ℝ (Φ t) x)
  lev : ∀ t x, H (Φ t x) = H x
  der : ∀ t, ∀ x, H x = 1 → HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t
  inv : ∀ t, ∀ x, H x = 1 → fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x)

private theorem ApdRF.total {H : V 1 → ℝ} {Φ : ℝ → V 1 → V 1} (R : ApdRF H Φ) (t : ℝ) {x : V 1} (hx : H x = 1) (s : ℝ) (v : V 1) :
    fderiv ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) (t, x) (s, v) = s • reeb H (Φ t x) + fderiv ℝ (Φ t) x v := by
  have d := R.sm.differentiable (by simp) (t, x)
  have e1 := (apd_curve d ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)) rfl).unique (R.der t x hx)
  have e2 : fderiv ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) (t, x) (0, v) = fderiv ℝ (Φ t) x v := by
    have h1 : HasFDerivAt (Φ t) ((fderiv ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (V 1))) x :=
      HasFDerivAt.comp x (f := fun y : V 1 => ((t, y) : ℝ × V 1)) d.hasFDerivAt ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    rw [h1.fderiv]; rfl
  have : ((s, v) : ℝ × V 1) = s • ((1 : ℝ), (0 : V 1)) + ((0 : ℝ), v) := by simp
  rw [this, map_add, map_smul, e1, e2]

private theorem ApdRF.uniq {H : V 1 → ℝ} {Φ : ℝ → V 1 → V 1} (R : ApdRF H Φ) {y : ℝ → V 1} {M : ℝ} (hy : ∀ s, |s| < M → H (y s) = 1 ∧ HasDerivAt y (reeb H (y s)) s)
    {s : ℝ} (hs : |s| < M) : y s = Φ s (y 0) := by
  have hd : ∀ s, |s| < M → HasDerivAt (fun s => Φ (-s) (y s)) 0 s := fun s hs => by
    have h1 := apd_curve (R.sm.differentiable (by simp) (-s, y s)) ((hasDerivAt_neg s).prodMk (hy s hs).2) rfl
    rw [R.total _ (hy s hs).1, R.inv _ _ (hy s hs).1, neg_one_smul, neg_add_cancel] at h1
    exact h1
  have hm : ∀ s, s ∈ Set.Ioo (-M) M ↔ |s| < M := fun s => abs_lt.symm
  have h2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun s hs => (hd s ((hm s).1 hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s ((hm s).1 hs)).deriv) ((hm s).2 hs) ((hm 0).2 (by rw [abs_zero]; exact (abs_nonneg s).trans_lt hs))
  simp only [neg_zero, R.zero] at h2
  rw [← h2, R.grp, add_neg_cancel, R.zero]

/-- Reeb trajectories with the same initial point agree. -/
private theorem apd_uniq {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {y₁ y₂ : ℝ → V 1} (h1 : IsReebTrajectory H y₁)
    (h2 : IsReebTrajectory H y₂) (h : y₁ 0 = y₂ 0) : y₁ = y₂ := by
  obtain ⟨Φ, r1, r2, r3, r4, r5, r6⟩ := exists_reebFlow H hH
  have R : ApdRF H Φ := ⟨r1, r2, r3, r4, r5, fun t x hx => (r6 t x hx).1, fun t x hx => (r6 t x hx).2.1⟩
  funext s
  rw [R.uniq (M := |s| + 1) (fun s _ => ⟨h1.1 s, h1.2 s⟩) (s := s) (by linarith),
    R.uniq (M := |s| + 1) (fun s _ => ⟨h2.1 s, h2.2 s⟩) (s := s) (by linarith), h]

private theorem apd_scale_pos {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {p : V 1} (hp : p ≠ 0) :
    0 < scaleToS H p := by
  have h : ∃ r : ℝ, 0 < r ∧ H (r • p) = 1 := (hH.2.1 p hp).exists
  rw [scaleToS, dif_pos h]
  exact (Classical.choose_spec h).1

/-- A prime Reeb orbit containing the antipode of one of its points is half-period symmetric. -/
private theorem apd_half {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) (he : ∀ x, H (-x) = H x)
    (Q : ReebOrbit H) (hQ : Q.IsPrime) (h0 : -Q.x 0 ∈ Set.range Q.x) : ∀ t, Q.x (t + Q.T / 2) = -Q.x t := by
  obtain ⟨-, -, -, -, -, -, sR, -⟩ := even_level_symmetry H he
  obtain ⟨a, ha⟩ := h0
  have key : ∀ y₁ y₂ : ℝ → V 1, IsReebTrajectory H y₁ → IsReebTrajectory H y₂ → y₁ 0 = y₂ 0 → y₁ = y₂ :=
    fun y₁ y₂ h1 h2 h => apd_uniq hH h1 h2 h
  have hT := Q.T_pos
  have hsh : ∀ a, IsReebTrajectory H (fun t => Q.x (t + a)) := fun a =>
    ⟨fun t => Q.mem _, fun t => HasDerivAt.comp_add_const t a (Q.hasDerivAt (t + a))⟩
  have hng : IsReebTrajectory H (fun t => -Q.x t) :=
    ⟨fun t => (he _).trans (Q.mem t), fun t => by rw [sR]; exact HasDerivAt.fun_neg (Q.hasDerivAt t)⟩
  have h1 : ∀ t, Q.x (t + a) = -Q.x t := congrFun (key _ _ (hsh a) hng (by simp only [zero_add]; exact ha))
  have hper : ∀ n : ℤ, ∀ t, Q.x (t + n * Q.T) = Q.x t := fun n t => (show Function.Periodic Q.x Q.T from Q.periodic).int_mul n t
  -- the representative of `a` in `[0, T)`
  set b := a - ⌊a / Q.T⌋ * Q.T with hb
  have hb0 : 0 ≤ b := by
    have := Int.floor_le (a / Q.T); rw [le_div_iff₀ hT] at this; linarith
  have hb1 : b < Q.T := by
    have := Int.lt_floor_add_one (a / Q.T); rw [div_lt_iff₀ hT] at this; linarith
  have h2 : ∀ t, Q.x (t + b) = -Q.x t := fun t => by
    rw [← h1, ← hper ⌊a / Q.T⌋ (t + b)]; congr 1; rw [hb]; ring
  have hne : ∀ t, Q.x t ≠ -Q.x t := fun t h => apd_ne_zero hH (Q.mem t) (self_eq_neg.1 h)
  have hbp : 0 < b := lt_of_le_of_ne hb0 fun h => hne 0 (by rw [← h2, ← h, add_zero])
  have h3 : Q.x (b + b) = Q.x 0 := by rw [h2]; nth_rw 1 [← zero_add b]; rw [h2, neg_neg]
  have h4 : b + b = Q.T := by
    rcases lt_trichotomy (b + b) Q.T with h | h | h
    · exact absurd h3 (hQ _ (by linarith) h)
    · exact h
    · refine absurd ?_ (hQ (b + b - Q.T) (by linarith) (by linarith))
      rw [← Q.periodic, sub_add_cancel, h3]
  have h5 : Q.T / 2 = b := by linarith
  rw [h5]; exact h2

/-- A plane through a prescribed point, for one nondegenerate level. -/
private theorem apd_plane_through (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ReebOrbit H) (hQp : Q.IsPrime)
    (hQ : ∀ R : ReebOrbit H, R.T ≤ Q.T → R.IsNondegenerate ∧ R.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J₀ u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf Q 1)
    (hu₀e : IsEmbeddedPlane u₀) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (γ : ℝ) (hγ : 0 < γ) (hγT : γ < Q.T) (p : V 1) (hp : H p = 1) (hpQ : p ∉ Set.range Q.x) :
    (embeddedFastPlaneSet H J Q {p} γ).Nonempty := by
  obtain ⟨u, h1, h2, h3⟩ :=
    exists_embedded_fastPlane_of_isCompatibleXiStructure H hH Q hQp hQ J₀ hJ₀ u₀ hu₀ hu₀P hu₀e J hJ
  obtain ⟨g, hg, hg1, hg2⟩ := exists_pos_lt_period_gap H hH Q.T (fun R hR => (hQ R hR).1)
  obtain ⟨U, hU⟩ := exists_planeOpenBook_of_isSeqCompact H hH J hJ Q (hQ Q le_rfl).2 g hg (hg1 Q le_rfl)
    (fun K hK hK0 hKQ => isSeqCompact_embeddedFastPlaneSet H hH J hJ Q hQ g hg hg1 hg2 K hK hK0 hKQ)
    u h1 h2 h3 1 le_rfl
  obtain ⟨-, -, hfast, -, huniq, -, -⟩ := hU
  obtain ⟨⟨θ, z⟩, ⟨-, hz⟩, -⟩ := huniq p hp hpQ
  obtain ⟨v, hv, -⟩ := exists_mem_embeddedFastPlaneSet_of_isEmbeddedPlane H hH J hJ Q γ hγ hγT
    (fun z => U (θ, z)) (hfast θ).1 (hfast θ).2.1 (hfast θ).2.2 z
  have hz' : proj H (U (θ, z)) = p := hz
  simp only [hz'] at hv
  exact ⟨v, hv⟩

end FiniteEnergyPlane

namespace HryniewiczCriterion

open FiniteEnergyPlane Filter Topology
open scoped ContDiff

private theorem exists_antipodal_disk_section_aux (H₀ : R4 → ℝ)
    (hS : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (heven : ∀ x, H₀ (-x) = H₀ x) (hdc : IsDynamicallyConvex H₀)
    (P : PeriodicOrbit H₀) (hP : P.IsPrime) (hsym : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (hu : IsUnknotted H₀ P) (hsl : HasSelfLinkingNumber H₀ P (-1)) :
    ∃ e : Plane → R4, IsDiskLikeGlobalSectionMap H₀ P e ∧
      ∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk,
        (e u = -e v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u) := by
  obtain ⟨Hs, hSk, hnd, hjet', hconv⟩ := exists_nondegenerate_approx_fixing_orbits H₀ hS P P
  have hjet : ∀ k, ∀ y ∈ P.image, Hs k y = H₀ y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H₀ y :=
    fun k y hy => hjet' k y (Or.inl hy)
  have hcz := czIndex_ge_three_of_bounded_action_approx H₀ hS hdc Hs hSk hconv
  let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
  let Hk : ℕ → V 1 → ℝ := fun k y => Hs k (fun k => y (Fin.cast (by norm_num) k))
  have hH : FiniteEnergyPlane.IsStrictlyStarShapedLevel H := (periodicOrbit_bridge H₀).1.2 hS
  have hHk : ∀ k, FiniteEnergyPlane.IsStrictlyStarShapedLevel (Hk k) := fun k => (periodicOrbit_bridge (Hs k)).1.2 (hSk k)
  have hc1 : JHolomorphic.TendstoCInftyLocOn Hk H Set.univ := fun K _ hK m => hconv m K hK
  obtain ⟨Q, hQp, hQr, hQT⟩ := exists_isPrime_reebOrbit H₀ hS P hP
  change ReebOrbit H at Q
  have hQcz : Q.IsCZAtLeast 3 := fun R _ _ Y hY => hdc R Y hY
  obtain ⟨J, Js, hJ, hJs, hJc, hJe⟩ := exists_even_isCompatibleXiStructure_tendsto H hH Hk hHk hc1
  obtain ⟨γ, hγ, hγT⟩ : ∃ γ > 0, ∀ R : ReebOrbit H, γ < R.T := by
    obtain ⟨a, ha, h⟩ := exists_period_lower_bound H hH
    exact ⟨a / 2, by positivity, fun R => by have := h R; linarith⟩
  -- a point off the orbit
  obtain ⟨p₀, hp₀, hp₀Q⟩ : ∃ p₀ : V 1, H p₀ = 1 ∧ p₀ ∉ Set.range Q.x := by
    obtain ⟨e, ⟨-, hinj, -⟩, hmem, hbd⟩ := hu
    have h0 : (0 : Plane) ∈ closedUnitDisk := by simp [closedUnitDisk]
    refine ⟨ofR4 (e 0), hmem ⟨0, h0, rfl⟩, ?_⟩
    rw [hQr]
    rintro ⟨τ, hτ⟩
    have h1 : P.x τ = e 0 := by
      funext i
      exact congrFun hτ (Fin.cast (by norm_num) i)
    have h2 : e 0 ∈ e '' unitCircle := by rw [hbd]; exact ⟨τ, h1⟩
    obtain ⟨w, hw, hwe⟩ := h2
    have h3 : w = 0 := hinj (show w ∈ closedUnitDisk from le_of_eq hw) h0 hwe
    rw [h3] at hw
    simp [unitCircle] at hw
  have hp₀0 : p₀ ≠ 0 := apd_ne_zero hH hp₀
  -- planes for the approximating levels
  obtain ⟨K₀, hK₀⟩ := exists_fastPlane_of_isUnknotted_of_selfLinking H₀ hS P hP hu hsl Hs hSk hnd hjet hconv hcz
  obtain ⟨K₁, hK₁⟩ := hcz Q.T
  have hplane : ∀ k, max K₀ K₁ ≤ k → ∃ Qk : ReebOrbit (Hk k), Set.range Qk.x = Set.range Q.x ∧ Qk.T = Q.T ∧
      (embeddedFastPlaneSet (Hk k) (Js k) Qk {proj (Hk k) p₀} γ).Nonempty := by
    intro k hk
    have hX : ∀ t, hamiltonianVectorField (Hs k) (P.x t) = hamiltonianVectorField H₀ (P.x t) := fun t => by
      simp only [hamiltonianVectorField, partialDeriv, (hjet k (P.x t) ⟨t, rfl⟩).2]
    let Pk : PeriodicOrbit (Hs k) :=
      ⟨P.x, P.T, P.T_pos, ⟨fun t => by rw [hX]; exact P.trajectory.1 t,
        fun t => (hjet k (P.x t) ⟨t, rfl⟩).1.trans (P.trajectory.2 t)⟩, P.periodic⟩
    obtain ⟨Qk, h1, h2, h3, J', hJ', u₀, h4, h5, h6⟩ := hK₀ k ((le_max_left _ _).trans hk) Pk rfl rfl
    change ReebOrbit (Hk k) at Qk
    have hT : Qk.T = Q.T := h3.trans hQT.symm
    have hr : Set.range Qk.x = Set.range Q.x := h2.trans hQr.symm
    have hall : ∀ R : ReebOrbit (Hk k), R.T ≤ Qk.T → R.IsNondegenerate ∧ R.IsCZAtLeast 3 := by
      intro R hR
      constructor
      · obtain ⟨R', hR1, hR2⟩ := ((periodicOrbit_bridge (Hs k)).2 (hSk k)).2 R
        exact (isNondegenerate_bridge (Hs k) (hSk k) R' R hR1.symm hR2).2 (fun Y hY => hnd k R' Y hY)
      · intro R' _ hT' Y hY
        exact hK₁ k ((le_max_right _ _).trans hk) R' Y hY
          ((integral_liouvilleForm_eq (Hs k) R').le.trans (hT'.symm.le.trans (hR.trans hT.le)))
    refine ⟨Qk, hr, hT, apd_plane_through (Hk k) (hHk k) Qk h1 hall J' hJ' u₀ h4 h5 h6 (Js k) (hJs k) γ hγ
      (by rw [hT]; exact hγT Q) _ (proj_mem_energySurface (Hk k) (hHk k) p₀ hp₀0) ?_⟩
    rw [hr]
    rintro ⟨τ, hτ⟩
    exact hp₀Q ⟨τ, apd_eq_of_smul hH (apd_scale_pos (hHk k) hp₀0) hp₀ (Q.mem τ) hτ⟩
  -- the compact set
  set K : Set (V 1) := (fun r : ℝ => r • p₀) '' Set.Icc (1 / 2) 2 with hK
  have hKc : IsCompact K := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hK0 : (0 : V 1) ∉ K := by
    rintro ⟨r, hr, h⟩
    rcases smul_eq_zero.1 h with h | h
    · rw [h] at hr; norm_num at hr
    · exact hp₀0 h
  have hKQ : ∀ y ∈ K, proj H y ∉ Set.range Q.x := by
    rintro y ⟨r, hr, rfl⟩
    simp only
    rw [proj_smul_eq_of_mem_energySurface H hH p₀ hp₀ r (by linarith [hr.1])]
    exact hp₀Q
  have hsc : ∀ᶠ k in atTop, proj (Hk k) p₀ ∈ K := by
    have h1 := (tendsto_scaleToS_of_tendsto H hH Hk hHk (fun m _ K hK => hconv m K hK) p₀ hp₀).1
    have h2 : Tendsto (fun k : ℕ => (k, p₀)) atTop (atTop ×ˢ 𝓝 p₀) := tendsto_id.prodMk tendsto_const_nhds
    filter_upwards [(h1.comp h2).eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))]
      with k hk
    exact ⟨_, hk, rfl⟩
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hsc
  set N := max (max K₀ K₁) K₂ with hN
  have hplane' : ∀ k, ∃ Qk : ReebOrbit (Hk (k + N)), Set.range Qk.x = Set.range Q.x ∧ Qk.T = Q.T ∧
      ∃ v, v ∈ embeddedFastPlaneSet (Hk (k + N)) (Js (k + N)) Qk K γ := by
    intro k
    obtain ⟨Qk, h1, h2, v, ⟨⟨h3, h4, h5, h6⟩, h7⟩⟩ :=
      hplane (k + N) ((le_max_left _ _).trans (Nat.le_add_left _ _))
    refine ⟨Qk, h1, h2, v, ⟨⟨h3, h4, ?_, h6⟩, h7⟩⟩
    rw [Set.mem_singleton_iff.1 h5]
    exact hK₂ _ ((le_max_right _ _).trans (Nat.le_add_left _ _))
  choose Qs hQs1 hQs2 v hv using hplane'
  have hlink : ∀ R : PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P.image → LinksNontrivially P R :=
    fun R hR => links_nontrivially_of_unknotted_selfLinking H₀ hS hdc P hP hu hsl R hR
  have shift : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {f : ℕ → X → Y} {g : X → Y} {O : Set X}, JHolomorphic.TendstoCInftyLocOn f g O →
      JHolomorphic.TendstoCInftyLocOn (fun k => f (k + N)) g O := by
    intro X Y _ _ _ _ f g O h A hA hAc m U hU
    exact (tendsto_add_atTop_nat N).eventually (h A hA hAc m U hU)
  obtain ⟨-, -, u, ⟨⟨hu1, hu2, -, -⟩, hu3⟩, -⟩ := exists_subseq_tendsto_embeddedFastPlane_of_tendsto H hH
    (fun k => Hk (k + N)) (fun k => hHk _) (shift hc1) J hJ (fun k => Js (k + N)) (fun k => hJs _) (shift hJc)
    Q hQp hQcz Qs hQs1 hQs2 P hP hQr hlink γ hγ hγT K hKc hK0 hKQ v hv
  -- compactness for the limit level
  have hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range Q.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J Q K γ) := by
    intro K hK hK0 hKQ w hw
    have cst : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (g : X → Y), JHolomorphic.TendstoCInftyLocOn (fun _ => g) g Set.univ := by
      intro X Y _ _ _ _ g A _ _ m U hU
      exact Eventually.of_forall fun n x _ => refl_mem_uniformity hU
    exact exists_subseq_tendsto_embeddedFastPlane_of_tendsto H hH (fun _ => H) (fun _ => hH) (cst H) J hJ
      (fun _ => J) (fun _ => hJ) (cst J) Q hQp hQcz (fun _ => Q) (fun _ => rfl) (fun _ => rfl) P hP hQr hlink
      γ hγ hγT K hK hK0 hKQ w hw
  obtain ⟨U, hU⟩ := exists_planeOpenBook_of_isSeqCompact H hH J hJ Q hQcz γ hγ (hγT Q) hΛ u hu1 hu2 hu3 1 le_rfl
  have he : ∀ y, H (-y) = H y := fun y => heven _
  have hhalf : ∀ t, Q.x (t + Q.T / 2) = -Q.x t := apd_half hH he Q hQp (by
    obtain ⟨τ, hτ⟩ : Q.x 0 ∈ Set.range (fun τ => ofR4 (P.x τ)) := by rw [← hQr]; exact ⟨0, rfl⟩
    rw [hQr]
    exact ⟨τ + P.T / 2, by simp only at hτ ⊢; rw [hsym, ← hτ]; rfl⟩)
  obtain ⟨e, F, C, κ, ε, ⟨a1, a2, a3, a4, a5, a6⟩, hF, hFe, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, hanti⟩ :=
    exists_antipodal_global_section_with_standard_collar H hH J hJ Q hQp hQcz he (hJe he) hhalf 1 le_rfl U hU
  obtain ⟨page, hob⟩ := exists_transverse_disk_openBook_with_phase_of_global_section H hH Q hQp e a1 a2 a3 a4 a5 a6 F hF hFe C κ ε
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 P hP hQr
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hob
  have hsec := isDiskLikeGlobalSectionMap_of_transverse_open_book H₀ hS P (fun Y hY => hdc P Y hY) page ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  refine ⟨page 0, hsec 0, ?_⟩
  have hinj := (b3 0).2.1
  have hc : ∀ u ∈ closedUnitDisk, u ∉ unitCircle → u ∈ openUnitDisk := fun u hu hu' => lt_of_le_of_ne hu hu'
  have hcirc : ∀ u ∈ unitCircle, ∃ t, u = circlePoint t := by
    intro u hu
    have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
    let z : ℂ := ⟨u 0, u 1⟩
    have hz : ‖z‖ = 1 := by
      have : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; linarith
      nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := by rintro h; rw [h] at hz; simp at hz
    refine ⟨z.arg / (2 * Real.pi), ?_⟩
    have h2 : 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg := by field_simp
    ext i
    fin_cases i
    · simp [circlePoint, h2, Complex.cos_arg hz0, hz, z]
    · simp [circlePoint, h2, Complex.sin_arg, hz, z]
  have hcm : ∀ t, circlePoint t ∈ unitCircle := fun t => by
    simp [unitCircle, circlePoint]
  have hch : ∀ t, circlePoint (t + 1 / 2) = -circlePoint t := fun t => by
    have : 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi := by ring
    ext i; fin_cases i <;> simp only [circlePoint, this, Real.cos_add_pi, Real.sin_add_pi] <;> simp
  have hsub : unitCircle ⊆ closedUnitDisk := fun u hu => le_of_eq hu
  have hn : ∀ u ∈ unitCircle, -u ∈ unitCircle ∧ page 0 (-u) = -page 0 u := by
    intro u hu
    obtain ⟨t, rfl⟩ := hcirc u hu
    rw [← hch]
    refine ⟨hcm _, ?_⟩
    rw [b5, b5, ← hsym]; congr 1; ring
  have hop : ∀ u ∈ openUnitDisk, ofR4 (page 0 u) ∈ Set.range e := by
    intro u hu
    have h1 : H (ofR4 (page 0 u)) = 1 := b4 0 ⟨u, le_of_lt (show u 0 ^ 2 + u 1 ^ 2 < 1 from hu), rfl⟩
    refine (hFe _ h1 ?_).1 (by rw [b9 0 u hu]; simp)
    rw [hQr]
    rintro ⟨τ, hτ⟩
    have h2 : P.x τ = page 0 u := by
      funext i; exact congrFun hτ (Fin.cast (by norm_num) i)
    have h3 : page 0 (circlePoint (τ / P.T)) = page 0 u := by
      rw [b5, mul_div_cancel₀ _ P.T_pos.ne', h2]
    have h4 := hinj (hsub (hcm _)) (show u 0 ^ 2 + u 1 ^ 2 ≤ 1 from le_of_lt (show u 0 ^ 2 + u 1 ^ 2 < 1 from hu)) h3
    have h5 : u ∈ unitCircle := by rw [← h4]; exact hcm _
    exact absurd h5 (ne_of_lt hu)
  intro u hu v hv
  constructor
  · intro huv
    by_cases h1 : v ∈ unitCircle
    · obtain ⟨h2, h3⟩ := hn v h1
      have h4 := hinj hu (hsub h2) (huv.trans h3.symm)
      rw [h4]; exact ⟨h2, h1, (neg_neg v).symm⟩
    · by_cases h2 : u ∈ unitCircle
      · obtain ⟨h3, h4⟩ := hn u h2
        have h5 := hinj hv (hsub h3) (by rw [h4, huv, neg_neg])
        exact absurd (by rw [h5]; exact h3) h1
      · obtain ⟨z, hz⟩ := hop u (hc u hu h2)
        obtain ⟨z', hz'⟩ := hop v (hc v hv h1)
        exact absurd (by rw [hz, hz', huv]; rfl) (hanti z z')
  · rintro ⟨h1, -, rfl⟩
    rw [(hn u h1).2, neg_neg]

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (heven : ∀ x, H (-x) = H x) (hdc : IsDynamicallyConvex H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (hsym : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (hu : IsUnknotted H P) (hsl : HasSelfLinkingNumber H P (-1)) :
    ∃ e : Plane → R4, IsDiskLikeGlobalSectionMap H P e ∧
      ∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk,
        (e u = -e v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u) :=
  exists_antipodal_disk_section_aux H hS heven hdc P hP hsym hu hsl

end

namespace HryniewiczCriterion

/-- Antipodally symmetric disk-like sections. Let `H` be an even function with strictly star-shaped,
dynamically convex level `{H = 1}`, and let `P` be a prime periodic orbit which reaches the antipodal
point after half its period, is unknotted and has self-linking number `-1`. Then `P` bounds a disk-like
global surface of section `D` whose interior is disjoint from `-D`: two points of the closed disk have
antipodal images exactly when they are opposite points of the boundary circle. -/
theorem exists_antipodal_disk_section (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (heven : ∀ x, H (-x) = H x) (hdc : IsDynamicallyConvex H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (hsym : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (hu : IsUnknotted H P) (hsl : HasSelfLinkingNumber H P (-1)) :
    ∃ e : Plane → R4, IsDiskLikeGlobalSectionMap H P e ∧
      ∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk,
        (e u = -e v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u) := by
  first
  | exact _root_.solution H hS heven hdc P hP hsym hu hsl
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
