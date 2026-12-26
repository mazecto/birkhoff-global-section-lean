import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_FiniteEnergyPlane_continuousOn_piDs
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_proj_aCoord_of_level_tendsto
import Theorems.Thm_JHolomorphic_tendsto_fderiv_of_tendstoCInftyLocOn

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem l5_mem {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n) (hy : y ≠ 0) : H (proj H y) = 1 := by
  have e : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold proj scaleToS
  rw [dif_pos e]
  exact (Classical.choose_spec e).2

private theorem l5_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (U : Set X) :
    JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => g) g U := fun K _ _ m =>
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

private theorem l5_j0 {n : ℕ} : Continuous (j0 : V n → V n) := by
  refine continuous_pi fun k => ?_
  unfold j0
  split_ifs
  · exact (continuous_apply _).neg
  · exact continuous_apply _

private theorem l5_liouville {n : ℕ} : Continuous fun p : V n × V n => liouville p.1 p.2 := by
  unfold liouville omega0 dot
  exact (continuous_finset_sum _ fun k _ =>
    ((continuous_apply k).comp (l5_j0.comp continuous_fst)).mul ((continuous_apply k).comp continuous_snd)).div_const 2

/-- Joint limits of the Reeb field. -/
private theorem l5_reeb {n : ℕ} {ι : Type*} (l : Filter ι) (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (Hk : ι → V n → ℝ)
    (x : ι → V n) (X : V n) (hX : H X = 1) (hx : Tendsto x l (𝓝 X))
    (hd : Tendsto (fun i => fderiv ℝ (Hk i) (x i)) l (𝓝 (fderiv ℝ H X))) :
    Tendsto (fun i => reeb (Hk i) (x i)) l (𝓝 (reeb H X)) := by
  have hg : Tendsto (fun i => grad (Hk i) (x i)) l (𝓝 (grad H X)) :=
    tendsto_pi_nhds.2 fun k => ((continuous_eval_const (Pi.single k (1 : ℝ) : V n)).tendsto _).comp hd
  have hh : Tendsto (fun i => hamVF (Hk i) (x i)) l (𝓝 (hamVF H X)) := (l5_j0.tendsto _).comp hg
  have hL := (l5_liouville.tendsto (X, hamVF H X)).comp (hx.prodMk_nhds hh)
  exact (hL.inv₀ (reeb_spec H hH X hX).1.ne').smul hh

private theorem l5_toR4 : Continuous toR4 := continuous_pi fun k => continuous_apply _

private theorem l5_ofR4 : ContDiff ℝ ∞ ofR4 := contDiff_pi.2 fun k => contDiff_apply ℝ ℝ _

private theorem l5_omegaR : Continuous fun p : HryniewiczCriterion.R4 × HryniewiczCriterion.R4 =>
    HryniewiczCriterion.omega0 p.1 p.2 := by
  unfold HryniewiczCriterion.omega0
  fun_prop

private theorem l5_ofR4_toR4 (x : V 1) : ofR4 (toR4 x) = x := by
  funext k; simp [ofR4, toR4]

private theorem l5_transv (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (X : V 1) (hX : H X = 1) :
    fderiv ℝ (fun z => H (ofR4 z)) (toR4 X) (toR4 X) ≠ 0 := by
  have h1 : IsBoundedLinearMap ℝ ofR4 := by
    refine IsLinearMap.mk' ofR4 ⟨fun _ _ => rfl, fun _ _ => rfl⟩ |>.toContinuousLinearMap.isBoundedLinearMap
  have h2 : HasFDerivAt ofR4 h1.toContinuousLinearMap (toR4 X) := h1.hasFDerivAt
  have h3 : HasFDerivAt H (fderiv ℝ H X) (ofR4 (toR4 X)) := by
    rw [l5_ofR4_toR4]; exact (hH.1.differentiable (by simp) X).hasFDerivAt
  have h4 := (h3.comp (toR4 X) h2).fderiv
  have h5 : fderiv ℝ (fun z => H (ofR4 z)) (toR4 X) = (fderiv ℝ H X).comp h1.toContinuousLinearMap := h4
  rw [h5]
  have : (fderiv ℝ H X).comp h1.toContinuousLinearMap (toR4 X) = fderiv ℝ H X X := by
    show fderiv ℝ H X (ofR4 (toR4 X)) = _
    rw [l5_ofR4_toR4]
  rw [this]
  exact (hH.2.2 X hX).ne'

private theorem l5_raw {ι : Type*} (l : Filter ι) (G : HryniewiczCriterion.R4 → ℝ) (Gk : ι → HryniewiczCriterion.R4 → ℝ)
    (Q : HryniewiczCriterion.R4 → HryniewiczCriterion.R4) (hQ : Continuous Q)
    (x : ι → HryniewiczCriterion.R4) (X : HryniewiczCriterion.R4) (hx : Tendsto x l (𝓝 X))
    (hd : Tendsto (fun i => fderiv ℝ (Gk i) (x i)) l (𝓝 (fderiv ℝ G X))) (hX : fderiv ℝ G X X ≠ 0) (hX0 : X ≠ 0) :
    Tendsto (fun i => (HryniewiczCriterion.euclidNorm (x i))⁻¹ • HryniewiczCriterion.xiFrameRaw (Gk i) Q (x i)) l
      (𝓝 ((HryniewiczCriterion.euclidNorm X)⁻¹ • HryniewiczCriterion.xiFrameRaw G Q X)) := by
  have hQx : Tendsto (fun i => Q (x i)) l (𝓝 (Q X)) := (hQ.tendsto _).comp hx
  have hN : Continuous HryniewiczCriterion.euclidNorm := by
    unfold HryniewiczCriterion.euclidNorm HryniewiczCriterion.dot4; fun_prop
  have hN0 : HryniewiczCriterion.euclidNorm X ≠ 0 := by
    intro h
    apply hX0
    have hnn : 0 ≤ ∑ i, X i * X i := Finset.sum_nonneg fun i _ => mul_self_nonneg (X i)
    have h1 : ∑ i, X i * X i = 0 := by
      unfold HryniewiczCriterion.euclidNorm HryniewiczCriterion.dot4 at h
      refine (Real.sqrt_eq_zero hnn).1 ?_
      simpa [Fin.sum_univ_four] using h
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (X i))).1 h1 i (Finset.mem_univ i)
    simpa using this
  have hap : ∀ {y : ι → HryniewiczCriterion.R4} {Y}, Tendsto y l (𝓝 Y) →
      Tendsto (fun i => fderiv ℝ (Gk i) (x i) (y i)) l (𝓝 (fderiv ℝ G X Y)) := fun {y Y} hy =>
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := HryniewiczCriterion.R4) (F := ℝ)).continuous.tendsto (_, _)).comp
      (hd.prodMk_nhds hy)
  exact (((hN.tendsto _).comp hx).inv₀ hN0).smul (hQx.sub (((hap hQx).div (hap hx) hX).smul hx))

private theorem tendstoLocallyUniformlyOn_piDs_of_level_tendsto_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V 1) (w : ℂ → V 1)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : JHolomorphic.TendstoCInftyLocOn v w W) :
    (∀ k, ContinuousOn (piDs (Hs k) (v k)) W) ∧ ContinuousOn (piDs H w) W ∧
      TendstoLocallyUniformlyOn (fun k => piDs (Hs k) (v k)) (piDs H w) atTop W := by
  have hwc := continuousOn_piDs H hH W hW w hw hw0
  refine ⟨fun k => continuousOn_piDs (Hs k) (hHs k) W hW (v k) (hv k).1 (hv k).2, hwc, ?_⟩
  have hpr : ∀ G : V 1 → ℝ, IsStrictlyStarShapedLevel G → ContDiffOn ℝ ∞ (proj G) {y : V 1 | y ≠ 0} := fun G hG y hy =>
    (contDiffAt_aCoord_proj G hG y hy).2.contDiffWithinAt
  have hc := tendstoCInftyLocOn_comp (X := ℂ) (Y := V 1) (Z := V 1) hW
    (isOpen_ne : IsOpen {y : V 1 | y ≠ 0}) v w (fun k => proj (Hs k)) (proj H)
    (fun k => (hv k).1) hw (fun k => hpr _ (hHs k)) (hpr H hH) (fun k z hz => (hv k).2 z hz) (fun z hz => hw0 z hz) hvw
    (tendstoCInftyLocOn_proj_aCoord_of_level_tendsto H hH Hs hHs hconv).1
  have hcR := tendstoCInftyLocOn_comp (X := HryniewiczCriterion.R4) (Y := V 1) (Z := ℝ) isOpen_univ isOpen_univ
    (fun _ => ofR4) ofR4 Hs H (fun _ => l5_ofR4.contDiffOn) l5_ofR4.contDiffOn (fun k => (hHs k).1.contDiffOn)
    hH.1.contDiffOn (fun _ _ _ => trivial) (fun _ _ => trivial) (l5_const _ _) hconv
  have hpw : ContDiffOn ℝ ∞ (proj H ∘ w) W := (hpr H hH).comp hw fun z hz => hw0 z hz
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  rw [hW.nhdsWithin_eq hz]
  have hfst : Tendsto (Prod.fst : ℕ × ℂ → ℕ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℂ → ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  obtain ⟨h1, h2⟩ := JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn hW _ _ hpw hc (atTop ×ˢ 𝓝 z) Prod.fst hfst
    Prod.snd z hz hsnd
  have hX : H (proj H (w z)) = 1 := l5_mem H hH _ (hw0 z hz)
  have hX0 : proj H (w z) ≠ 0 := fun h => by
    have := hH.2.2 _ hX; rw [h] at this; simp at this
  have hr := l5_reeb _ H hH (fun p : ℕ × ℂ => Hs p.1) (fun p => proj (Hs p.1) (v p.1 p.2)) _ hX h1
    (JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn isOpen_univ Hs H hH.1.contDiffOn hconv _ Prod.fst hfst _ _ trivial h1).2
  have hD : Tendsto (fun p : ℕ × ℂ => ds (fun z => proj (Hs p.1) (v p.1 z)) p.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (ds (fun z => proj H (w z)) z)) := ((continuous_eval_const (1 : ℂ)).tendsto _).comp h2
  have hpi : Tendsto (fun p : ℕ × ℂ => piXi (Hs p.1) (proj (Hs p.1) (v p.1 p.2))
      (ds (fun z => proj (Hs p.1) (v p.1 z)) p.2)) (atTop ×ˢ 𝓝 z)
      (𝓝 (piXi H (proj H (w z)) (ds (fun z => proj H (w z)) z))) :=
    hD.sub (((l5_liouville.tendsto (_, _)).comp (h1.prodMk_nhds hD)).smul hr)
  have hRx : Tendsto (fun p : ℕ × ℂ => toR4 (proj (Hs p.1) (v p.1 p.2))) (atTop ×ˢ 𝓝 z) (𝓝 (toR4 (proj H (w z)))) :=
    (l5_toR4.tendsto _).comp h1
  have hRv := (l5_toR4.tendsto _).comp hpi
  have hRd := (JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn isOpen_univ _ _ (hH.1.comp l5_ofR4).contDiffOn hcR _
    Prod.fst hfst _ _ trivial hRx).2
  have hR0 : toR4 (proj H (w z)) ≠ 0 := fun h => hX0 (by rw [← l5_ofR4_toR4 (proj H (w z)), h]; rfl)
  have hq1 : Continuous HryniewiczCriterion.quatQ1 := by unfold HryniewiczCriterion.quatQ1; fun_prop
  have hq2 : Continuous HryniewiczCriterion.quatQ2 := by unfold HryniewiczCriterion.quatQ2; fun_prop
  have hf1 := l5_raw _ (fun z => H (ofR4 z)) (fun p : ℕ × ℂ => fun z => Hs p.1 (ofR4 z)) _ hq2 _ _ hRx hRd
    (l5_transv H hH _ hX) hR0
  have hf2 := l5_raw _ (fun z => H (ofR4 z)) (fun p : ℕ × ℂ => fun z => Hs p.1 (ofR4 z)) _ hq1 _ _ hRx hRd
    (l5_transv H hH _ hX) hR0
  have hc0 := (l5_omegaR.tendsto (_, _)).comp (hRv.prodMk_nhds hf2)
  have hc1 := (l5_omegaR.tendsto (_, _)).comp (hf1.prodMk_nhds hRv)
  have hG : Tendsto (fun p : ℕ × ℂ => piDs (Hs p.1) (v p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (piDs H w z)) :=
    (Complex.equivRealProdCLM.symm.continuous.tendsto (_, _)).comp (hc0.prodMk_nhds hc1)
  have hF : Tendsto (fun p : ℕ × ℂ => piDs H w p.2) (atTop ×ˢ 𝓝 z) (𝓝 (piDs H w z)) :=
    (hwc.continuousAt (hW.mem_nhds hz)).tendsto.comp hsnd
  exact (hF.prodMk_nhds hG).mono_right (nhds_le_uniformity _)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V 1) (w : ℂ → V 1)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : JHolomorphic.TendstoCInftyLocOn v w W) :
    (∀ k, ContinuousOn (piDs (Hs k) (v k)) W) ∧ ContinuousOn (piDs H w) W ∧
      TendstoLocallyUniformlyOn (fun k => piDs (Hs k) (v k)) (piDs H w) atTop W :=
  tendstoLocallyUniformlyOn_piDs_of_level_tendsto_aux H hH Hs hHs hconv W hW v w hv hw hw0 hvw

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Convergence of `π ∂ₛu` along converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc(ℝ⁴)`, with strictly
star-shaped levels, and let `v k → w` in `C^∞_loc(W)` be smooth maps into `ℝ⁴ \ {0}`. Then the functions `piDs (Hs k) (v k)` and
`piDs H w` are continuous on `W`, and `piDs (Hs k) (v k) → piDs H w` locally uniformly on `W`. -/
theorem tendstoLocallyUniformlyOn_piDs_of_level_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V 1) (w : ℂ → V 1)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : JHolomorphic.TendstoCInftyLocOn v w W) :
    (∀ k, ContinuousOn (piDs (Hs k) (v k)) W) ∧ ContinuousOn (piDs H w) W ∧
      TendstoLocallyUniformlyOn (fun k => piDs (Hs k) (v k)) (piDs H w) atTop W := by
  first
  | exact _root_.solution H hH Hs hHs hconv W hW v w hv hw hw0 hvw
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
