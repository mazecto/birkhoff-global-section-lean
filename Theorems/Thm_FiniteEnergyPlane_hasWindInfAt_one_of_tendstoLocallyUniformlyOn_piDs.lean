import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_continuousOn_piDs
import Theorems.Thm_FiniteEnergyPlane_continuousAt_xiCoordC_prod
import Theorems.Thm_FiniteEnergyPlane_dlambdaEnergy_univ_eq_of_isNondegenerateEnd
import Theorems.Thm_FiniteEnergyPlane_exists_lipschitzOnWith_reeb
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.Thm_FiniteEnergyPlane_hasWindInfAt_cylInf_of_hasLoopWind
import Theorems.Thm_FiniteEnergyPlane_exists_hasWindPi_of_nondegenerate
import Theorems.Thm_FiniteEnergyPlane_piDs_ne_zero_iff_dlambdaDensity_pos

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem fwa_proj_mem {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : H (proj H y) = 1 := by
  obtain ⟨r, ⟨hr0, hr1⟩, -⟩ := hH.2.1 y hy
  have e : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := ⟨r, hr0, hr1⟩
  unfold proj scaleToS
  rw [dif_pos e]
  exact (Classical.choose_spec e).2

private theorem fwa_joint {Y : Type*} [NormedAddCommGroup Y] (F : ℕ → ℂ → Y) (f : ℂ → Y) (S : Set ℂ)
    (hS : TendstoUniformlyOn F f atTop S) (γ : ℝ → ℂ) (hγ : ∀ t, γ t ∈ S)
    (hfc : Continuous fun t => f (γ t)) (x : ℝ) :
    Tendsto (fun y : ℕ × ℝ => F y.1 (γ y.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f (γ x))) := by
  have h1 : TendstoUniformly (fun k t => F k (γ t)) (fun t => f (γ t)) atTop := by
    rw [← tendstoUniformlyOn_univ]
    have := hS.comp γ
    have e : γ ⁻¹' S = Set.univ := Set.eq_univ_of_forall hγ
    rw [e] at this
    exact this
  have h2 := tendstoLocallyUniformly_iff_forall_tendsto.1 h1.tendstoLocallyUniformly x
  have h3 : Tendsto (fun y : ℕ × ℝ => f (γ y.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f (γ x))) :=
    (hfc.tendsto x).comp tendsto_snd
  exact h3.congr_uniformity h2

private theorem fwa_re_pos (a g : ℂ) (m : ℝ) (ha : m ≤ ‖a‖) (hd : ‖g - a‖ < m) :
    0 < (starRingEnd ℂ g * a).re := by
  set d := g - a with hd'
  have hg : g = a + d := by rw [hd']; ring
  have e : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e2 : (starRingEnd ℂ g * a).re = ‖a‖ ^ 2 + (starRingEnd ℂ d * a).re := by
    rw [hg, map_add, add_mul, e, Complex.add_re, Complex.ofReal_re]
  have h3 : |(starRingEnd ℂ d * a).re| ≤ ‖d‖ * ‖a‖ := by
    have := Complex.abs_re_le_norm (starRingEnd ℂ d * a)
    rwa [norm_mul, RCLike.norm_conj] at this
  rw [e2]
  have h4 := (abs_le.1 h3).1
  nlinarith [norm_nonneg a, norm_nonneg d]

private theorem fwa_liouville_continuous : Continuous fun q : V 1 × V 1 => liouville q.1 q.2 := by
  simp only [liouville, omega0, dot]
  refine Continuous.div_const (continuous_finset_sum _ fun k _ => ?_) _
  refine Continuous.mul ?_ ((continuous_apply k).comp continuous_snd)
  simp only [j0]
  split_ifs
  · exact ((continuous_apply _).comp continuous_fst).neg
  · exact (continuous_apply _).comp continuous_fst

private theorem fwa_xi_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {ι : Type*} (l : Filter ι)
    (X Y : V 1) (x y : ι → V 1) (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) (hX : H X = 1) :
    Tendsto (fun i => xiCoordC H (x i) (y i)) l (𝓝 (xiCoordC H X Y)) := by
  have hc : ContinuousAt (fun q : V 1 × V 1 => xiCoordC H q.1 q.2) (X, Y) :=
    continuousAt_xiCoordC_prod H hH hX
  exact Tendsto.comp (f := fun i => (x i, y i)) hc (hx.prodMk_nhds hy)

private theorem fwa_piXi_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {ι : Type*} (l : Filter ι)
    (X D : V 1) (x d : ι → V 1) (hx : Tendsto x l (𝓝 X)) (hd : Tendsto d l (𝓝 D))
    (hS : ∀ i, x i ∈ energySurface H) (hX : H X = 1) :
    Tendsto (fun i => piXi H (x i) (d i)) l (𝓝 (piXi H X D)) := by
  obtain ⟨Lip, hLip⟩ := exists_lipschitzOnWith_reeb H hH
  have hcw : ContinuousWithinAt (reeb H) (energySurface H) X := hLip.continuousOn X hX
  have hin : Tendsto x l (𝓝[energySurface H] X) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall hS⟩
  have hreeb : Tendsto (fun i => reeb H (x i)) l (𝓝 (reeb H X)) := hcw.tendsto.comp hin
  have hLv : Tendsto (fun i => liouville (x i) (d i)) l (𝓝 (liouville X D)) :=
    Tendsto.comp (f := fun i => (x i, d i)) (fwa_liouville_continuous.tendsto (X, D))
      (hx.prodMk_nhds hd)
  exact hd.sub (hLv.smul hreeb)

private theorem fwa_ccw_periodic (R : ℝ) : Function.Periodic (ccwLoop R) 1 := by
  intro t
  simp only [ccwLoop]
  congr 1
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem fwa_ccw_contDiff (R : ℝ) : ContDiff ℝ ∞ (ccwLoop R) := by
  unfold ccwLoop
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (Complex.contDiff_exp.comp (h1.mul contDiff_const))

private theorem fwa_ccw_norm (s t : ℝ) (hs : 0 < s) : ‖ccwLoop s t‖ = s := by
  simp only [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem fwa_periodic_unif {F : Type*} [NormedAddCommGroup F] (f : ℕ → ℝ → F)
    (g : ℝ → F) (hf : ∀ k, Function.Periodic (f k) 1) (hg : Function.Periodic g 1)
    (h : TendstoUniformlyOn f g atTop (Set.Icc 0 1)) : TendstoUniformly f g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with k hk t
  have ht : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have e1 : f k t = f k (Int.fract t) := by
    rw [Int.fract, ← (hf k).sub_int_mul_eq ⌊t⌋, mul_one]
  have e2 : g t = g (Int.fract t) := by
    rw [Int.fract, ← hg.sub_int_mul_eq ⌊t⌋, mul_one]
  rw [e1, e2]
  exact hk _ ht

private theorem fwa_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (U : Set X) :
    JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => g) g U := fun K _ _ m =>
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

/-- A tail of a `C^∞_loc`-convergent sequence converges on any smaller set. -/
private theorem fwa_tail {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : ℕ → X → Y) (g : X → Y) (U U' : Set X)
    (hU : U' ⊆ U) (hf : JHolomorphic.TendstoCInftyLocOn f g U) (N : ℕ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => f (k + N)) g U' := by
  intro K hK hKc m
  have h := hf K (hK.trans hU) hKc m
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  exact (tendsto_add_atTop_nat N).eventually (h ε hε)

private theorem hasWindInfAt_one_of_tendstoLocallyUniformlyOn_piDs_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J Set.univ w) (P : ReebOrbit H)
    (hinf : IsNondegenerateEnd H w cylInf P 1)
    (G : ℕ → ℂ → ℂ) (hG : ∀ k, Continuous (G k)) (hG0 : ∀ k z, G k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn G (piDs H w) atTop Set.univ) :
    HasWindInfAt H w cylInf 1 1 := by
  have hpos : dlambdaEnergy H Set.univ w ≠ 0 := by
    rw [dlambdaEnergy_univ_eq_of_isNondegenerateEnd H hH J hJ w hw P hinf]
    simpa using P.T_pos
  obtain ⟨Γ, hΓ0⟩ : ∃ Γ : Finset ℂ, Γ = ∅ := ⟨∅, rfl⟩
  have hU : ((↑Γ)ᶜ : Set ℂ) = Set.univ := by simp [hΓ0]
  have hΓ : ∀ z ∈ Γ, ∃ Pz : ReebOrbit H, IsNondegenerateEnd H w (cylEndAt z) Pz (-1) := by simp [hΓ0]
  rw [← hU] at hw hpos
  classical
  have hUo : IsOpen ((↑Γ)ᶜ : Set ℂ) := Γ.finite_toSet.isClosed.isOpen_compl
  -- `piDs` of the limit is not identically zero
  have hne : ∃ z ∉ Γ, piDs H w z ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hpos
    unfold dlambdaEnergy
    rw [setLIntegral_congr_fun (g := fun _ => 0) hUo.measurableSet ?_]
    · simp
    · intro z hz
      have hzΓ : z ∉ Γ := fun h => hz (Finset.mem_coe.2 h)
      refine ENNReal.ofReal_eq_zero.2 (not_lt.1 fun h => ?_)
      exact (piDs_ne_zero_iff_dlambdaDensity_pos H hH J hJ _ hUo w hw.2.1 hw.2.2.1 hz).2 h
        (hcon z hzΓ)
  obtain ⟨-, k, -, Z, hZ, -⟩ := exists_hasWindPi_of_nondegenerate H hH J hJ Γ w hw P hinf hΓ hne
  set R₁ : ℝ := 1 + ∑ z ∈ Z, ‖z‖ + ∑ z ∈ Γ, ‖z‖ with hR₁
  have hZs : 0 ≤ ∑ z ∈ Z, ‖z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΓs : 0 ≤ ∑ z ∈ Γ, ‖z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR₁1 : 1 ≤ R₁ := by linarith
  have hmem : ∀ z : ℂ, R₁ < ‖z‖ → z ∈ ((↑Γ)ᶜ : Set ℂ) := by
    intro z hz hzΓ
    have := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_coe.1 hzΓ)
    linarith
  have hzf : ∀ z : ℂ, R₁ < ‖z‖ → piDs H w z ≠ 0 := by
    intro z hz h0
    have hzZ := (hZ z).2 ⟨fun h => hmem z hz (Finset.mem_coe.2 h), h0⟩
    have h1 := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _) hzZ
    linarith
  have hk : ∀ ρ > R₁, HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0 := by
    intro ρ hρ
    have hρ0 : 0 < ρ := by linarith
    set L : ℝ → ℂ := ccwLoop ρ with hL
    have hLc : Continuous L := (fwa_ccw_contDiff ρ).continuous
    have hLn : ∀ t, ‖L t‖ = ρ := fun t => fwa_ccw_norm ρ t hρ0
    have hLS : ∀ t, L t ∈ sphere (0 : ℂ) ρ := fun t => mem_sphere_zero_iff_norm.2 (hLn t)
    set g : ℕ → ℝ → ℂ := fun k t => G k (L t) with hg
    set fL : ℝ → ℂ := fun t => piDs H w (L t) with hfL
    have hfc : Continuous fL :=
      (continuousOn_piDs H hH _ hUo w hw.1 hw.2.1).comp_continuous hLc
        (fun t => hmem _ (by rw [hLn t]; exact hρ))
    have hfper : Function.Periodic fL 1 := fun t => by
      show piDs H w (ccwLoop ρ (t + 1)) = piDs H w (ccwLoop ρ t)
      rw [fwa_ccw_periodic ρ t]
    have hgper : ∀ k, Function.Periodic (g k) 1 := fun k t => by
      show G k (ccwLoop ρ (t + 1)) = G k (ccwLoop ρ t)
      rw [fwa_ccw_periodic ρ t]
    have hf0' : ∀ t, fL t ≠ 0 := fun t => hzf _ (by rw [hLn t]; exact hρ)
    have ghas : ∀ k, HasLoopWind (g k) 0 := by
      intro k
      have h := hasLoopWind_ccwLoop_eq_sum (G k) ∅ 0 ρ hρ0 (by simp) (hG k).continuousOn
        (fun z _ => hG0 k z) (fun _ => 0) (by simp)
      simpa only [zero_add, Finset.sum_empty] using h
    have hloc : TendstoLocallyUniformly g fL atTop :=
      (tendstoLocallyUniformlyOn_univ.1 hconv).comp L hLc
    have hunO : TendstoUniformlyOn g fL atTop (Set.Icc 0 1) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
        hloc.tendstoLocallyUniformlyOn
    have hun : TendstoUniformly g fL atTop := fwa_periodic_unif g fL hgper hfper hunO
    obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      ⟨0, by simp⟩ hfc.norm.continuousOn
    have hm : 0 < ‖fL t₀‖ := norm_pos_iff.2 (hf0' t₀)
    have hmin : ∀ t, ‖fL t₀‖ ≤ ‖fL t‖ := by
      intro t
      obtain ⟨y, hy, hyt⟩ := hfper.exists_mem_Ico₀ one_pos t
      rw [hyt]
      exact ht₀ ⟨hy.1, hy.2.le⟩
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformly_iff.1 hun _ hm).exists
    refine hasLoopWind_of_re_conj_mul_pos (ghas k) hfc hfper fun t => ?_
    refine fwa_re_pos _ _ _ (hmin t) ?_
    have := hk t
    rwa [dist_comm, dist_eq_norm] at this
  have := hasWindInfAt_cylInf_of_hasLoopWind H hH J hJ _ hUo w hw.1 hw.2.1 hw.2.2.1 R₁ hmem 0 hk
  simpa using this

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J Set.univ w) (P : ReebOrbit H)
    (hinf : IsNondegenerateEnd H w cylInf P 1)
    (g : ℕ → ℂ → ℂ) (hg : ∀ k, Continuous (g k)) (hg0 : ∀ k z, g k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn g (piDs H w) atTop Set.univ) :
    HasWindInfAt H w cylInf 1 1 :=
  hasWindInfAt_one_of_tendstoLocallyUniformlyOn_piDs_aux H hH J hJ w hw P hinf g hg hg0 hconv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The winding number at `∞` of a plane whose `π ∂ₛw` is a limit of nowhere vanishing functions (Hryniewicz (2012), (14)–(16)). Let
`w` be a finite-energy plane with a nondegenerate end at `∞` asymptotic to `P`. If `π ∂ₛw`, in the global frame of `ξ`, is a locally
uniform limit of nowhere vanishing continuous functions `ℂ → ℂ`, then `π ∂ₛw` has winding number `1` at `∞`. -/
theorem hasWindInfAt_one_of_tendstoLocallyUniformlyOn_piDs (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J Set.univ w) (P : ReebOrbit H)
    (hinf : IsNondegenerateEnd H w cylInf P 1)
    (g : ℕ → ℂ → ℂ) (hg : ∀ k, Continuous (g k)) (hg0 : ∀ k z, g k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn g (piDs H w) atTop Set.univ) :
    HasWindInfAt H w cylInf 1 1 := by
  first
  | exact _root_.solution H hH J hJ w hw P hinf g hg hg0 hconv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
