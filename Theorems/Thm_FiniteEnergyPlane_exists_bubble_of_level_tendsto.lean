import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_exists_blowup_points
import Theorems.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.Thm_FiniteEnergyPlane_plane_asymptotics
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_tendsto_gradNorm_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_lintegral_energyDensity_le_liminf_of_level_tendsto
import Theorems.Thm_JHolomorphic_tendsto_fderiv_of_tendstoCInftyLocOn

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem bu_plane {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (v : ℕ → ℂ → V n) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop atTop) (hv : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (ball 0 (ρ k)) (v k))
    (C : ℝ) (hC : ∀ k, energy (Hs k) (ball 0 (ρ k)) (v k) ≤ ENNReal.ofReal C)
    (hgrad : ∀ k, ∀ z ∈ ball (0 : ℂ) (ρ k), gradNorm (Hs k) (v k) z ≤ 2)
    (ha0 : ∀ k, aCoord (Hs k) (v k 0) = 0) (hg0 : ∀ k, gradNorm (Hs k) (v k) 0 = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J Set.univ w ∧
      (∃ z₁ z₂, w z₁ ≠ w z₂) ∧ energy H Set.univ w ≤ ENNReal.ofReal C ∧
      ∀ R : ℝ, dlambdaEnergy H (ball 0 R) w ≤
        liminf (fun j => dlambdaEnergy (Hs (φ j)) (ball 0 R) (v (φ j))) atTop := by
  have hdiff : ∀ k, ∀ z ∈ ball (0 : ℂ) (ρ k), DifferentiableAt ℝ (v k) z := fun k z hz =>
    ((hv k).1.differentiableOn (by simp) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have habd : ∀ k, ∀ z ∈ ball (0 : ℂ) (ρ k), |aCoord (Hs k) (v k z)| ≤ 2 * ‖z‖ := by
    intro k z hz
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (ρ k) :=
      mem_ball_self (lt_of_le_of_lt (norm_nonneg z) (mem_ball_zero_iff.1 hz))
    have hd : ∀ x ∈ ball (0 : ℂ) (ρ k), DifferentiableAt ℝ (fun z => aCoord (Hs k) (v k z)) x :=
      fun x hx => ((contDiffAt_aCoord_proj _ (hHs k) _ ((hv k).2.1 x hx)).1.differentiableAt (by simp)).comp x (hdiff k x hx)
    have hb : ∀ x ∈ ball (0 : ℂ) (ρ k), ‖fderiv ℝ (fun z => aCoord (Hs k) (v k z)) x‖ ≤ 2 :=
      fun x hx => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hgrad k x hx)
    have := (convex_ball (0 : ℂ) (ρ k)).norm_image_sub_le_of_norm_fderiv_le hd hb h0 hz
    rw [ha0 k, sub_zero, sub_zero, Real.norm_eq_abs] at this
    exact this
  have hUW : ∀ K ⊆ (Set.univ : Set ℂ), IsCompact K → ∀ᶠ k in atTop, K ⊆ ball (0 : ℂ) (ρ k) := fun K _ hKc => by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball (0 : ℂ)
    filter_upwards [hρ.eventually (eventually_ge_atTop R)] with k hk
    exact hR.trans (ball_subset_ball hk)
  obtain ⟨φ, hφ, w, hw, hEw, hwc⟩ := exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto H hH Hs hHs hconv
    J hJ Js hJs hJconv Set.univ isOpen_univ (fun k => ball 0 (ρ k)) (fun _ => isOpen_ball) hUW v hv C hC
    (fun K hK hKc => by
      obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball (0 : ℂ)
      refine ⟨max (2 * R) 2, ?_⟩
      filter_upwards [hUW K hK hKc] with k hk z hz
      have h1 := habd k z (hk hz)
      have h2 := mem_ball_zero_iff.1 (hR hz)
      exact ⟨h1.trans ((by linarith : 2 * ‖z‖ ≤ 2 * R).trans (le_max_left _ _)), (hgrad k z (hk hz)).trans (le_max_right _ _)⟩)
  have hφt := hφ.tendsto_atTop
  have hc' : JHolomorphic.TendstoCInftyLocOn (fun k => Hs (φ k)) H Set.univ := fun K hK hKc m u hu =>
    hφt.eventually (hconv K hK hKc m u hu)
  refine ⟨φ, hφ, w, hw, ?_, hEw, fun R => ?_⟩
  · by_contra hcon
    push_neg at hcon
    have hz0 : gradNorm H w 0 = 0 := by
      unfold gradNorm
      rw [show (fun z => aCoord H (w z)) = fun _ => aCoord H (w 0) by
          funext z; rw [hcon z 0],
        show (fun z => proj H (w z)) = fun _ => proj H (w 0) by funext z; rw [hcon z 0]]
      simp
    have hwb : JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w (ball 0 1) := fun K _ hKc => hwc K (Set.subset_univ _) hKc
    have hl := (tendsto_gradNorm_of_level_tendsto H hH (fun k => Hs (φ k)) (fun k => hHs _) hc' (ball 0 1) isOpen_ball
      (fun k => v (φ k)) w (by
        filter_upwards [(hρ.comp hφt).eventually (eventually_ge_atTop 1)] with k hk z hz
        exact ⟨hdiff _ z (ball_subset_ball hk hz), (hv _).2.1 z (ball_subset_ball hk hz)⟩)
      (hw.1.mono (Set.subset_univ _)) (fun z _ => hw.2.1 z trivial) hwb atTop id tendsto_id (fun _ => 0) 0
      (mem_ball_self one_pos) tendsto_const_nhds).2
    simp only [hg0, hz0, id] at hl
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl)
  · have hd1 : ∀ (H : V n → ℝ) (u : ℂ → V n) z, energyDensity H (fun _ => (1 : ℝ)) u z = dlambdaDensity H u z := by
      intro H u z
      simp [energyDensity, dlambdaDensity]
    have := lintegral_energyDensity_le_liminf_of_level_tendsto H hH (fun k => Hs (φ k)) (fun k => hHs _) hc' (ball 0 R)
      isOpen_ball (fun k => v (φ k)) w (by
        filter_upwards [(hρ.comp hφt).eventually (eventually_ge_atTop R)] with k hk
        exact ⟨((hv _).1.of_le (by simp)).mono (ball_subset_ball hk), fun z hz => (hv _).2.1 z (ball_subset_ball hk hz)⟩)
      ((hw.1.of_le (by simp)).mono (Set.subset_univ _)) (fun z _ => hw.2.1 z trivial)
      (fun z _ => JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn isOpen_univ _ _ hw.1 hwc atTop id tendsto_id (fun _ => z) z
        trivial tendsto_const_nhds) (fun _ => 1) contDiff_const
    simp only [hd1] at this
    exact this

private theorem exists_bubble_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (U : ℕ → Set ℂ) (hUo : ∀ k, IsOpen (U k)) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (u k)) (C : ℝ)
    (hC : ∀ k, energy (Hs k) (U k) (u k) ≤ ENNReal.ofReal C) (z : ℕ → ℂ) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hz : ∀ k, closedBall (z k) ρ₀ ⊆ U k)
    (hblow : Tendsto (fun k => gradNorm (Hs k) (u k) (z k)) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' : ℕ → ℂ, ∃ r : ℕ → ℝ, ∃ P : ReebOrbit H,
      Tendsto (fun j => ‖z (φ j) - z' j‖) atTop (𝓝 0) ∧ (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ (∀ j, ball (z' j) (r j) ⊆ U (φ j)) ∧ P.T ≤ C ∧
      ENNReal.ofReal P.T ≤
        limsup (fun j => dlambdaEnergy (Hs (φ j)) (ball (z' j) (r j)) (u (φ j))) atTop := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hblow.eventually (eventually_gt_atTop (0 : ℝ)))
  set HH : ℕ → V n → ℝ := fun k => Hs (k + N) with hHHdef
  set JJ : ℕ → V n → V n →L[ℝ] V n := fun k => Js (k + N) with hJJdef
  have hHH : ∀ k, IsStrictlyStarShapedLevel (HH k) := fun k => hHs _
  have hJJ : ∀ k, IsCompatibleXiStructure (HH k) (JJ k) := fun k => hJs _
  have hHc : JHolomorphic.TendstoCInftyLocOn HH H Set.univ := fun K hK hKc m u hu =>
    (tendsto_add_atTop_nat N).eventually (hconv K hK hKc m u hu)
  have hJc : JHolomorphic.TendstoCInftyLocOn JJ J Set.univ := fun K hK hKc m u hu =>
    (tendsto_add_atTop_nat N).eventually (hJconv K hK hKc m u hu)
  -- shifted data
  set uu : ℕ → ℂ → V n := fun k => u (k + N) with huu
  set UU : ℕ → Set ℂ := fun k => U (k + N) with hUU
  set zz : ℕ → ℂ := fun k => z (k + N) with hzz
  set g : ℕ → ℂ → ℝ := fun k => gradNorm (HH k) (uu k) with hg
  have hgc : ∀ k, ContinuousOn (g k) (UU k) := by
    intro k
    obtain ⟨hsm, hne, -, -⟩ := hu (k + N)
    have ho := hUo (k + N)
    obtain ⟨-, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn _ (hHH k) _ (hJJ k)
    have ha : ContDiffOn ℝ ∞ (fun z => aCoord (HH k) (u (k + N) z)) (U (k + N)) :=
      haCs.comp hsm (fun z hz => hne z hz)
    have hp : ContDiffOn ℝ ∞ (fun z => proj (HH k) (u (k + N) z)) (U (k + N)) :=
      hprojs.comp hsm (fun z hz => hne z hz)
    exact (ha.continuousOn_fderiv_of_isOpen ho (by simp)).norm.add
      (hp.continuousOn_fderiv_of_isOpen ho (by simp)).norm
  have hg0 : ∀ k w, 0 ≤ g k w := fun k w => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgpos : ∀ k, 0 < g k (zz k) := fun k => hN (k + N) (by omega)
  have hgblow : Tendsto (fun k => g k (zz k)) atTop atTop :=
    hblow.comp (tendsto_add_atTop_nat N)
  have hball : ∀ k, closedBall (zz k) ρ₀ ⊆ UU k := fun k => hz (k + N)
  obtain ⟨ζ, ε, hε, hε0, hεR, hzζ, hRpos, hsub, hdbl⟩ :=
    exists_blowup_points g UU zz ρ₀ hρ₀ hball hgc hg0 hgpos hgblow
  set R : ℕ → ℝ := fun k => g k (ζ k) with hR
  set a : ℕ → ℝ := fun k => aCoord (HH k) (uu k (ζ k)) with ha
  set c : ℕ → ℝ := fun k => Real.exp (-2 * a k) with hc
  have hcpos : ∀ k, 0 < c k := fun k => Real.exp_pos _
  set v : ℕ → ℂ → V n := fun k w => c k • uu k (ζ k + (R k)⁻¹ • w) with hv
  set ρ : ℕ → ℝ := fun k => ε k * R k with hρ
  have hD := fun k => rescale_isFiniteEnergyCurve (HH k) (hHH k) (JJ k) (hJJ k) (UU k) (hUo (k + N)) (uu k)
    (hu (k + N)) (ζ k) (R k)⁻¹ (inv_pos.2 (hRpos k)) (c k) (hcpos k)
  -- points of `ball 0 (ρ k)` land in `closedBall (ζ k) (ε k)`
  have hmem : ∀ k, ∀ w ∈ ball (0 : ℂ) (ρ k), ζ k + (R k)⁻¹ • w ∈ ball (ζ k) (ε k) := by
    intro k w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hRpos k)), inv_mul_lt_iff₀ (hRpos k)]
    simpa [hρ, mul_comm] using hw
  have hballU : ∀ k, ball (ζ k) (ε k) ⊆ UU k := fun k => ball_subset_closedBall.trans (hsub k)
  have hpre : ∀ k, ball (0 : ℂ) (ρ k) ⊆ {w | ζ k + (R k)⁻¹ • w ∈ UU k} :=
    fun k w hw => hballU k (hmem k w hw)
  -- the rescaled curves
  have hvfe : ∀ k, IsFiniteEnergyCurve (HH k) (JJ k) (ball 0 (ρ k)) (v k) := by
    intro k
    obtain ⟨⟨h1, h2, h3, h4⟩, -, -, -⟩ := hD k
    refine ⟨h1.mono (hpre k), fun w hw => h2 w (hpre k hw), fun w hw => h3 w (hpre k hw),
      lt_of_le_of_lt ?_ h4⟩
    exact iSup₂_mono fun φ _ => lintegral_mono_set (hpre k)
  have hvC : ∀ k, energy (HH k) (ball 0 (ρ k)) (v k) ≤ ENNReal.ofReal C := by
    intro k
    obtain ⟨-, -, -, hE⟩ := hD k
    calc energy (HH k) (ball 0 (ρ k)) (v k)
        ≤ energy (HH k) {w | ζ k + (R k)⁻¹ • w ∈ UU k} (v k) :=
          iSup₂_mono fun φ _ => lintegral_mono_set (hpre k)
      _ = energy (HH k) (UU k) (uu k) := (hE (UU k) subset_rfl (hUo (k + N)).measurableSet).1
      _ ≤ ENNReal.ofReal C := hC (k + N)
  have hvgrad : ∀ k, ∀ w ∈ ball (0 : ℂ) (ρ k), gradNorm (HH k) (v k) w ≤ 2 := by
    intro k w hw
    obtain ⟨-, -, hG, -⟩ := hD k
    rw [hG w (hpre k hw)]
    have h := hdbl k _ (ball_subset_closedBall (hmem k w hw))
    have hi := inv_pos.2 (hRpos k)
    calc (R k)⁻¹ * gradNorm (HH k) (uu k) (ζ k + (R k)⁻¹ • w) ≤ (R k)⁻¹ * (2 * R k) :=
          mul_le_mul_of_nonneg_left h hi.le
      _ = 2 := by rw [mul_left_comm, inv_mul_cancel₀ (hRpos k).ne', mul_one]
  have hεR' : Tendsto ρ atTop atTop := hεR
  have h0pre : ∀ k, ζ k + (R k)⁻¹ • (0 : ℂ) ∈ UU k := by
    intro k
    rw [smul_zero, add_zero]
    exact hsub k (mem_closedBall_self (hε k).le)
  have hva0 : ∀ k, aCoord (HH k) (v k 0) = 0 := by
    intro k
    obtain ⟨-, hA, -, -⟩ := hD k
    show aCoord (HH k) (c k • uu k (ζ k + (R k)⁻¹ • (0 : ℂ))) = 0
    rw [hA 0 (h0pre k)]
    simp only [smul_zero, add_zero, hc, Real.log_exp, ha]
    ring
  have hvg0 : ∀ k, gradNorm (HH k) (v k) 0 = 1 := by
    intro k
    obtain ⟨-, -, hG, -⟩ := hD k
    rw [hG 0 (h0pre k)]
    simp only [smul_zero, add_zero]
    exact inv_mul_cancel₀ (hRpos k).ne'
  obtain ⟨φ, hφ, w, hw, hnc, hEw, hlim⟩ := bu_plane H hH HH hHH hHc J hJ JJ hJJ hJc v ρ hεR' hvfe C
    hvC hvgrad hva0 hvg0
  -- the asymptotic orbit of the plane
  obtain ⟨hTpos, -, -, hseq⟩ := plane_asymptotics H hH J hJ w hw hnc
  obtain ⟨-, -, P, hPT, -⟩ := hseq (fun k => (k : ℝ)) tendsto_natCast_atTop_atTop
  set D := dlambdaEnergy H Set.univ w with hDdef
  have hDtop : D ≠ ⊤ := by
    intro h
    rw [h] at hTpos
    simp at hTpos
  have hTD : ENNReal.ofReal P.T = D := by rw [hPT, ENNReal.ofReal_toReal hDtop]
  -- `dλ`-energy is bounded by Hofer's energy
  have hDE : D ≤ energy H Set.univ w := by
    have hadm : Admissible (fun _ : ℝ => (1 : ℝ)) :=
      ⟨contDiff_const, monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (φ : ℝ → ℝ) (_ : Admissible φ) =>
      ∫⁻ z in Set.univ, ENNReal.ofReal (energyDensity H φ w z)) _ hadm)
    simp [hDdef, dlambdaEnergy, energyDensity, dlambdaDensity]
  have hTC : P.T ≤ C := by
    have h1 : ENNReal.ofReal P.T ≤ ENNReal.ofReal C := hTD ▸ hDE.trans hEw
    by_contra hlt
    push_neg at hlt
    have hC0 : C < 0 ∨ 0 ≤ C := lt_or_ge C 0
    rcases hC0 with hC0 | hC0
    · rw [ENNReal.ofReal_of_nonpos hC0.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
      linarith [P.T_pos]
    · exact absurd ((ENNReal.ofReal_le_ofReal_iff hC0).1 h1) (not_le.2 hlt)
  -- exhaustion by balls
  have hballs : Tendsto (fun N : ℕ => dlambdaEnergy H (ball 0 N) w) atTop (𝓝 D) := by
    set μ := volume.withDensity (fun z => ENNReal.ofReal (dlambdaDensity H w z)) with hμ
    have hmono : Monotone (fun N : ℕ => ball (0 : ℂ) N) :=
      fun i j hij => ball_subset_ball (by exact_mod_cast hij)
    have hU : (⋃ N : ℕ, ball (0 : ℂ) N) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      exact Set.mem_iUnion.2 ⟨N, mem_ball_zero_iff.2 hN⟩
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at h
    have e1 : ∀ s : Set ℂ, MeasurableSet s → μ s = dlambdaEnergy H s w := fun s hs => by
      rw [hμ, withDensity_apply _ hs]; rfl
    rw [e1 _ MeasurableSet.univ] at h
    refine h.congr fun N => ?_
    exact e1 _ measurableSet_ball
  -- targets below `T`
  set t : ℕ → ℝ≥0∞ := fun j : ℕ => ENNReal.ofReal (P.T - 1 / ((j : ℝ) + 1)) with ht
  have htlt : ∀ j, t j < D := by
    intro j
    rw [← hTD, ht]
    exact (ENNReal.ofReal_lt_ofReal_iff P.T_pos).2 (by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith)
  have htT : Tendsto t atTop (𝓝 (ENNReal.ofReal P.T)) := by
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub P.T
    simpa using this
  have hRad : ∀ j : ℕ, ∃ M : ℕ, (j : ℝ) + 1 ≤ M ∧ t j < dlambdaEnergy H (ball 0 M) w := by
    intro j
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((hballs.eventually (lt_mem_nhds (htlt j))).and
      (eventually_ge_atTop (j + 1)))
    refine ⟨M, ?_, (hM M le_rfl).1⟩
    exact_mod_cast (hM M le_rfl).2
  choose M hMj hMt using hRad
  -- `R k → ∞`
  have hRtop : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hεR
    filter_upwards [hε0.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with k hk
    have := hRpos k
    simp only [hρ]
    nlinarith [hε k]
  have hφt := hφ.tendsto_atTop
  have hP : ∀ j : ℕ, ∀ᶠ i in atTop, t j < dlambdaEnergy (HH (φ i)) (ball 0 (M j)) (v (φ i)) ∧
      (M j : ℝ) < ρ (φ i) ∧ ((j : ℝ) + 1) * M j ≤ R (φ i) := by
    intro j
    have e1 := eventually_lt_of_lt_liminf ((hMt j).trans_le (hlim (M j)))
    have e2 := (hεR.comp hφt).eventually (eventually_gt_atTop (M j : ℝ))
    have e3 := (hRtop.comp hφt).eventually (eventually_ge_atTop (((j : ℝ) + 1) * M j))
    filter_upwards [e1, e2, e3] with i h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ψ, hψ, hψP⟩ := extraction_forall_of_eventually hP
  have hφψ : Tendsto (fun j => φ (ψ j)) atTop atTop := hφt.comp hψ.tendsto_atTop
  have hMpos : ∀ j : ℕ, (0 : ℝ) < M j := fun j => by
    have := hMj j
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  refine ⟨fun j => φ (ψ j) + N, fun i j hij => by
      have := hφ (hψ hij)
      simp only
      omega,
    fun j => ζ (φ (ψ j)), fun j => M j / R (φ (ψ j)), P, ?_, ?_, ?_, ?_, hTC, ?_⟩
  · exact hzζ.comp hφψ
  · exact fun j => div_pos (hMpos j) (hRpos _)
  · refine squeeze_zero (fun j => (div_pos (hMpos j) (hRpos _)).le) (g := fun j : ℕ => 1 / ((j : ℝ) + 1))
      (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 := (hψP j).2.2
    rw [div_le_div_iff₀ (hRpos _) (by positivity)]
    linarith
  · intro j
    refine (ball_subset_ball ?_).trans (hballU (φ (ψ j)))
    have h2 := (hψP j).2.1
    rw [div_le_iff₀ (hRpos _)]
    simp only [hρ] at h2
    linarith
  · -- the `dλ`-energy on the small balls
    have heq : ∀ j, dlambdaEnergy (HH (φ (ψ j))) (ball (ζ (φ (ψ j))) (M j / R (φ (ψ j)))) (u (φ (ψ j) + N)) =
        dlambdaEnergy (HH (φ (ψ j))) (ball 0 (M j)) (v (φ (ψ j))) := by
      intro j
      set k := φ (ψ j) with hk
      obtain ⟨-, -, -, hE⟩ := hD k
      have hsubk : ball (ζ k) (M j / R k) ⊆ UU k := by
        refine (ball_subset_ball ?_).trans (hballU k)
        have h2 := (hψP j).2.1
        rw [div_le_iff₀ (hRpos _)]
        simp only [hρ] at h2
        linarith
      have h := (hE _ hsubk measurableSet_ball).2
      have hset : {w : ℂ | ζ k + (R k)⁻¹ • w ∈ ball (ζ k) (M j / R k)} = ball 0 (M j) := by
        ext x
        simp only [Set.mem_setOf_eq, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, sub_zero]
        rw [abs_inv, abs_of_pos (hRpos k), inv_mul_lt_iff₀ (hRpos k), mul_div_cancel₀ _ (hRpos k).ne']
      rw [hset] at h
      exact h.symm
    calc ENNReal.ofReal P.T = liminf t atTop := htT.liminf_eq.symm
      _ ≤ liminf (fun j => dlambdaEnergy (HH (φ (ψ j))) (ball (ζ (φ (ψ j))) (M j / R (φ (ψ j))))
            (u (φ (ψ j) + N))) atTop :=
          liminf_le_liminf (Eventually.of_forall fun j => by rw [heq j]; exact (hψP j).1.le)
      _ ≤ _ := liminf_le_limsup

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (U : ℕ → Set ℂ) (hUo : ∀ k, IsOpen (U k)) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (u k)) (C : ℝ)
    (hC : ∀ k, energy (Hs k) (U k) (u k) ≤ ENNReal.ofReal C) (z : ℕ → ℂ) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hz : ∀ k, closedBall (z k) ρ₀ ⊆ U k)
    (hblow : Tendsto (fun k => gradNorm (Hs k) (u k) (z k)) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' : ℕ → ℂ, ∃ r : ℕ → ℝ, ∃ P : ReebOrbit H,
      Tendsto (fun j => ‖z (φ j) - z' j‖) atTop (𝓝 0) ∧ (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ (∀ j, ball (z' j) (r j) ⊆ U (φ j)) ∧ P.T ≤ C ∧
      ENNReal.ofReal P.T ≤
        limsup (fun j => dlambdaEnergy (Hs (φ j)) (ball (z' j) (r j)) (u (φ j))) atTop :=
  exists_bubble_of_level_tendsto_aux H hH Hs hHs hconv J hJ Js hJs hJconv U hUo u hu C hC z ρ₀ hρ₀ hz hblow

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Bubbling-off for converging contact forms (Hofer (1993); Hryniewicz (2014), § 3.3). Let `Hs k → H` and `Js k → J` in `C^∞_loc`,
with strictly star-shaped levels and compatible structures, and let `u k` be finite-energy curves for `(Hs k, Js k)` on open sets
`U k`, of energy at most `C`. Let the gradients of `u k` blow up along points `z k` with `closedBall (z k) ρ₀ ⊆ U k`. Then there are a
periodic orbit `P` of `H` of period at most `C`, a subsequence and balls in `U (φ j)` that shrink to the points `z (φ j)`, such that the
upper limit of the `dλ`-energies of `u (φ j)` on these balls is at least `P.T`. -/
theorem exists_bubble_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (U : ℕ → Set ℂ) (hUo : ∀ k, IsOpen (U k)) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (u k)) (C : ℝ)
    (hC : ∀ k, energy (Hs k) (U k) (u k) ≤ ENNReal.ofReal C) (z : ℕ → ℂ) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hz : ∀ k, closedBall (z k) ρ₀ ⊆ U k)
    (hblow : Tendsto (fun k => gradNorm (Hs k) (u k) (z k)) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' : ℕ → ℂ, ∃ r : ℕ → ℝ, ∃ P : ReebOrbit H,
      Tendsto (fun j => ‖z (φ j) - z' j‖) atTop (𝓝 0) ∧ (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ (∀ j, ball (z' j) (r j) ⊆ U (φ j)) ∧ P.T ≤ C ∧
      ENNReal.ofReal P.T ≤
        limsup (fun j => dlambdaEnergy (Hs (φ j)) (ball (z' j) (r j)) (u (φ j))) atTop := by
  first
  | exact _root_.solution H hH Hs hHs hconv J hJ Js hJs hJconv U hUo u hu C hC z ρ₀ hρ₀ hz hblow
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
