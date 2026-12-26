import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_proj_aCoord_of_level_tendsto
import Theorems.Thm_JHolomorphic_tendsto_fderiv_of_tendstoCInftyLocOn

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The energy density as a function of the value and the derivative. -/
private noncomputable def l4G {n : ℕ} (H : V n → ℝ) (φ : ℝ → ℝ) (p : V n × (ℂ →L[ℝ] V n)) : ℝ :=
    deriv φ (aCoord H p.1) *
        (((fderiv ℝ (aCoord H) p.1).comp p.2) 1 *
            liouville (proj H p.1) (((fderiv ℝ (proj H) p.1).comp p.2) Complex.I) -
          ((fderiv ℝ (aCoord H) p.1).comp p.2) Complex.I *
            liouville (proj H p.1) (((fderiv ℝ (proj H) p.1).comp p.2) 1)) +
      φ (aCoord H p.1) *
        omega0 (((fderiv ℝ (proj H) p.1).comp p.2) 1)
          (((fderiv ℝ (proj H) p.1).comp p.2) Complex.I)

private theorem l4_pr {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ContDiffOn ℝ ∞ (proj H) {y : V n | y ≠ 0} ∧ ContDiffOn ℝ ∞ (aCoord H) {y : V n | y ≠ 0} :=
  ⟨fun y hy => (contDiffAt_aCoord_proj H hH y hy).2.contDiffWithinAt,
    fun y hy => (contDiffAt_aCoord_proj H hH y hy).1.contDiffWithinAt⟩

private theorem l4_eq {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (φ : ℝ → ℝ) (u : ℂ → V n) (z : ℂ)
    (hu : DifferentiableAt ℝ u z) (hne : u z ≠ 0) : energyDensity H φ u z = l4G H φ (u z, fderiv ℝ u z) := by
  have e1 : fderiv ℝ (fun z => aCoord H (u z)) z =
      (fderiv ℝ (aCoord H) (u z)).comp (fderiv ℝ u z) :=
    (((contDiffAt_aCoord_proj H hH _ hne).1.differentiableAt (by simp)).hasFDerivAt.comp z hu.hasFDerivAt).fderiv
  have e2 : fderiv ℝ (fun z => proj H (u z)) z =
      (fderiv ℝ (proj H) (u z)).comp (fderiv ℝ u z) :=
    (((contDiffAt_aCoord_proj H hH _ hne).2.differentiableAt (by simp)).hasFDerivAt.comp z hu.hasFDerivAt).fderiv
  simp only [energyDensity, ds, dt, e1, e2]
  rfl

private theorem l4_om {n : ℕ} {ι : Type*} {l : Filter ι} {f g : ι → V n} {a b : V n} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) : Tendsto (fun i => omega0 (f i) (g i)) l (𝓝 (omega0 a b)) := by
  have hj : Tendsto (fun i => j0 (f i)) l (𝓝 (j0 a)) := by
    have hc : Continuous (j0 : V n → V n) := by
      refine continuous_pi fun k => ?_
      unfold j0
      split_ifs
      · exact (continuous_apply _).neg
      · exact continuous_apply _
    exact (hc.tendsto a).comp hf
  unfold omega0 dot
  exact tendsto_finset_sum _ fun k _ => (tendsto_pi_nhds.1 hj k).mul (tendsto_pi_nhds.1 hg k)

private theorem l4_li {n : ℕ} {ι : Type*} {l : Filter ι} {f g : ι → V n} {a b : V n} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) : Tendsto (fun i => liouville (f i) (g i)) l (𝓝 (liouville a b)) := by
  unfold liouville
  exact (l4_om hf hg).div_const 2

private theorem l4_ev {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {ι : Type*} {l : Filter ι} {A : ι → Y →L[ℝ] Z} {A₀ : Y →L[ℝ] Z}
    {B : ι → X →L[ℝ] Y} {B₀ : X →L[ℝ] Y} (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) (x : X) :
    Tendsto (fun i => ((A i).comp (B i)) x) l (𝓝 ((A₀.comp B₀) x)) := by
  have h1 : Tendsto (fun i => B i x) l (𝓝 (B₀ x)) := ((continuous_eval_const x).tendsto B₀).comp hB
  have h2 := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Y) (F := Z)).continuous.tendsto (A₀, B₀ x)
  exact h2.comp (hA.prodMk_nhds h1)

/-- Joint limits of the density, from joint limits of the coordinates and their derivatives. -/
private theorem l4_lim {n : ℕ} {ι : Type*} (l : Filter ι) (H : V n → ℝ) (Hk : ι → V n → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (q : ι → V n × (ℂ →L[ℝ] V n)) (p : V n × (ℂ →L[ℝ] V n)) (hq : Tendsto (fun i => (q i).2) l (𝓝 p.2))
    (ha : Tendsto (fun i => aCoord (Hk i) (q i).1) l (𝓝 (aCoord H p.1)))
    (hda : Tendsto (fun i => fderiv ℝ (aCoord (Hk i)) (q i).1) l (𝓝 (fderiv ℝ (aCoord H) p.1)))
    (hpr : Tendsto (fun i => proj (Hk i) (q i).1) l (𝓝 (proj H p.1)))
    (hdp : Tendsto (fun i => fderiv ℝ (proj (Hk i)) (q i).1) l (𝓝 (fderiv ℝ (proj H) p.1))) :
    Tendsto (fun i => l4G (Hk i) φ (q i)) l (𝓝 (l4G H φ p)) := by
  have a1 := l4_ev hda hq 1
  have aI := l4_ev hda hq Complex.I
  have p1 := l4_ev hdp hq 1
  have pI := l4_ev hdp hq Complex.I
  have hdφ : Tendsto (fun i => deriv φ (aCoord (Hk i) (q i).1)) l (𝓝 (deriv φ (aCoord H p.1))) :=
    ((hφ.continuous_deriv le_rfl).tendsto _).comp ha
  have hφa : Tendsto (fun i => φ (aCoord (Hk i) (q i).1)) l (𝓝 (φ (aCoord H p.1))) := (hφ.continuous.tendsto _).comp ha
  have e1 := a1.mul (l4_li hpr pI)
  have e2 := aI.mul (l4_li hpr p1)
  have e3 := hφa.mul (l4_om p1 pI)
  have e4 := (hdφ.mul (e1.sub e2)).add e3
  unfold l4G
  exact e4

private theorem l4_cont {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (p : V n × (ℂ →L[ℝ] V n)) (hp : p.1 ≠ 0) : ContinuousAt (l4G H φ) p := by
  have hOo : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  have hn := hOo.mem_nhds hp
  obtain ⟨h1, h2⟩ := l4_pr H hH
  refine l4_lim (𝓝 p) H (fun _ => H) φ hφ id p continuousAt_snd ?_ ?_ ?_ ?_
  · exact (h2.continuousOn.continuousAt hn).comp continuousAt_fst
  · exact ((h2.continuousOn_fderiv_of_isOpen hOo (by simp)).continuousAt hn).comp continuousAt_fst
  · exact (h1.continuousOn.continuousAt hn).comp continuousAt_fst
  · exact ((h1.continuousOn_fderiv_of_isOpen hOo (by simp)).continuousAt hn).comp continuousAt_fst

private theorem lintegral_energyDensity_le_liminf_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n)
    (w : ℂ → V n) (hv : ∀ᶠ k in atTop, ContDiffOn ℝ 1 (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ 1 w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : ∀ z ∈ W, Tendsto (fun k => v k z) atTop (𝓝 (w z)) ∧
      Tendsto (fun k => fderiv ℝ (v k) z) atTop (𝓝 (fderiv ℝ w z)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    ∫⁻ z in W, ENNReal.ofReal (energyDensity H φ w z) ≤
      liminf (fun k => ∫⁻ z in W, ENNReal.ofReal (energyDensity (Hs k) φ (v k) z)) atTop := by
  obtain ⟨hcp, hca⟩ := tendstoCInftyLocOn_proj_aCoord_of_level_tendsto H hH Hs hHs hconv
  obtain ⟨hps, has⟩ := l4_pr H hH
  have hOo : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  -- shift to the good tail
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hv
  set f : ℕ → ℂ → ℝ≥0∞ := fun k z => ENNReal.ofReal (energyDensity (Hs (k + k₀)) φ (v (k + k₀)) z) with hf
  have hdiffk : ∀ k, ∀ z ∈ W, DifferentiableAt ℝ (v (k + k₀)) z := fun k z hz =>
    (((hk₀ (k + k₀) (by omega)).1.differentiableOn (by simp)) z hz).differentiableAt
      (hW.mem_nhds hz)
  have hmeas : ∀ k, AEMeasurable (f k) (volume.restrict W) := by
    intro k
    obtain ⟨hk1, hk2⟩ := hk₀ (k + k₀) (by omega)
    have hpair : ContinuousOn (fun z => (v (k + k₀) z, fderiv ℝ (v (k + k₀)) z)) W :=
      hk1.continuousOn.prodMk (hk1.continuousOn_fderiv_of_isOpen hW (by simp))
    have hc : ContinuousOn (fun z => energyDensity (Hs (k + k₀)) φ (v (k + k₀)) z) W := by
      intro z hz
      rw [continuousWithinAt_congr (fun z' hz' => l4_eq _ (hHs _) φ _ z' (hdiffk k z' hz') (hk2 z' hz'))
        (l4_eq _ (hHs _) φ _ z (hdiffk k z hz) (hk2 z hz))]
      exact (l4_cont _ (hHs _) φ hφ (v (k + k₀) z, fderiv ℝ (v (k + k₀)) z) (hk2 z hz)).comp_continuousWithinAt
        (f := fun z => (v (k + k₀) z, fderiv ℝ (v (k + k₀)) z)) (hpair z hz)
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hc.aemeasurable hW.measurableSet)
  have hlim : ∀ z ∈ W, Tendsto (fun k => f k z) atTop
      (𝓝 (ENNReal.ofReal (energyDensity H φ w z))) := by
    intro z hz
    have hwd : DifferentiableAt ℝ w z :=
      ((hw.differentiableOn (by simp)) z hz).differentiableAt (hW.mem_nhds hz)
    rw [l4_eq H hH φ w z hwd (hw0 z hz)]
    refine ENNReal.tendsto_ofReal ?_
    have hsh := tendsto_add_atTop_nat k₀
    have hz1 := (hvw z hz).1.comp hsh
    have hA := JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn hOo _ _ has hca atTop (fun k => k + k₀) hsh
      (fun k => v (k + k₀) z) (w z) (hw0 z hz) hz1
    have hP := JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn hOo _ _ hps hcp atTop (fun k => k + k₀) hsh
      (fun k => v (k + k₀) z) (w z) (hw0 z hz) hz1
    have h := l4_lim atTop H (fun k => Hs (k + k₀)) φ hφ (fun k => (v (k + k₀) z, fderiv ℝ (v (k + k₀)) z))
      (w z, fderiv ℝ w z) ((hvw z hz).2.comp hsh) hA.1 hA.2 hP.1 hP.2
    refine h.congr fun k => ?_
    exact (l4_eq _ (hHs _) φ _ z (hdiffk k z hz) ((hk₀ (k + k₀) (by omega)).2 z hz)).symm
  calc ∫⁻ z in W, ENNReal.ofReal (energyDensity H φ w z)
      = ∫⁻ z in W, liminf (fun k => f k z) atTop :=
        setLIntegral_congr_fun hW.measurableSet fun z hz => (hlim z hz).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ z in W, f k z) atTop := lintegral_liminf_le' hmeas
    _ = liminf (fun k => ∫⁻ z in W, ENNReal.ofReal (energyDensity (Hs k) φ (v k) z)) atTop :=
        liminf_nat_add (fun k => ∫⁻ z in W, ENNReal.ofReal (energyDensity (Hs k) φ (v k) z)) k₀

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n)
    (w : ℂ → V n) (hv : ∀ᶠ k in atTop, ContDiffOn ℝ 1 (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ 1 w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : ∀ z ∈ W, Tendsto (fun k => v k z) atTop (𝓝 (w z)) ∧
      Tendsto (fun k => fderiv ℝ (v k) z) atTop (𝓝 (fderiv ℝ w z)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    ∫⁻ z in W, ENNReal.ofReal (energyDensity H φ w z) ≤
      liminf (fun k => ∫⁻ z in W, ENNReal.ofReal (energyDensity (Hs k) φ (v k) z)) atTop :=
  lintegral_energyDensity_le_liminf_of_level_tendsto_aux H hH Hs hHs hconv W hW v w hv hw hw0 hvw φ hφ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Lower semicontinuity of the energy integrals along converging levels. Let `Hs k → H` in `C^∞_loc`, with strictly star-shaped
levels, and let `v k → w` pointwise with first derivatives on the open set `W`, all maps `C¹` with values in `V n \ {0}`. For
`φ ∈ C¹(ℝ)`, `∫_W (w*d(φ(a)λ))⁺ ≤ liminf ∫_W (v_k*d(φ(a_k)λ))⁺`. -/
theorem lintegral_energyDensity_le_liminf_of_level_tendsto {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n)
    (w : ℂ → V n) (hv : ∀ᶠ k in atTop, ContDiffOn ℝ 1 (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ 1 w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : ∀ z ∈ W, Tendsto (fun k => v k z) atTop (𝓝 (w z)) ∧
      Tendsto (fun k => fderiv ℝ (v k) z) atTop (𝓝 (fderiv ℝ w z)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    ∫⁻ z in W, ENNReal.ofReal (energyDensity H φ w z) ≤
      liminf (fun k => ∫⁻ z in W, ENNReal.ofReal (energyDensity (Hs k) φ (v k) z)) atTop := by
  first
  | exact _root_.solution H hH Hs hHs hconv W hW v w hv hw hw0 hvw φ hφ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
