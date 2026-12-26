import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_graphDbarOp_contDiffOn_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_graphDbarMap_mem_cylW1p_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_graphDbarJet_zero_section_contDiffOn_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_graphDbarPoint_jtilde_zero_eq_add
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

section




/-! # Derivative of the graph operator in the parameter direction -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KUNP

/-- If `γ : ℝ → L⁴` is differentiable at `0` and has representatives differentiable at `0` a.e.,
the derivatives agree a.e. -/
private lemma ae_eq_of_hasDerivAt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (γ : ℝ → Lp ℂ 4 μ) (T : Lp ℂ 4 μ) (hγ : HasDerivAt γ T 0) (s : ℝ) (hs : 0 < s)
    (φ : ℝ → α → ℂ) (hφ : ∀ t : ℝ, |t| < s → ⇑(γ t) =ᵐ[μ] φ t) (ψ : α → ℂ)
    (hψ : ∀ᵐ z ∂μ, HasDerivAt (fun t => φ t z) (ψ z) 0) : ⇑T =ᵐ[μ] ψ := by
  set t : ℕ → ℝ := fun n => s / ((n : ℝ) + 2) with ht
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have hts : ∀ n, |t n| < s := fun n => by
    rw [abs_of_pos (ht0 n), ht]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htl : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (ht0 n).ne'⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n => slope γ 0 (t n)) atTop (𝓝 T) :=
    (hasDerivAt_iff_tendsto_slope.1 hγ).comp htl
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h2 : ∀ᵐ z ∂μ, ∀ n, (slope γ 0 (t n)) z = slope (fun τ => φ τ z) 0 (t n) := by
    rw [ae_all_iff]
    intro n
    have e1 := Lp.coeFn_smul (t n - 0)⁻¹ (γ (t n) - γ 0)
    filter_upwards [e1, Lp.coeFn_sub (γ (t n)) (γ 0), hφ _ (hts n), hφ 0 (by simpa using hs)]
      with z a1 a2 a3 a4
    simp only [slope, vsub_eq_sub]
    rw [a1, Pi.smul_apply, a2, Pi.sub_apply, a3, a4]
  filter_upwards [hae, h2, hψ] with z b1 b2 b3
  have h3 : Tendsto (fun i => slope (fun τ => φ τ z) 0 (t (ns i))) atTop (𝓝 (ψ z)) :=
    ((hasDerivAt_iff_tendsto_slope.1 b3).comp htl).comp hns.tendsto_atTop
  refine tendsto_nhds_unique ?_ h3
  simpa only [b2] using b1

private lemma jet_zero_ae (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ) :
    (fun z => graphDbarJet Φ Jt Γ₀ z ((0 : CylJet2 Γ₀).1 z)
      ((cylWeight Γ₀ z)⁻¹ • (0 : CylJet2 Γ₀).2.1 z)
      (((cylWeight Γ₀ z)⁻¹) ^ 2 • (0 : CylJet2 Γ₀).2.2 z)) =ᵐ[cylDiskMeasure Γ₀]
      fun z => graphDbarJet Φ Jt Γ₀ z 0 0 0 := by
  have h1 := Lp.coeFn_zero ℂ 4 (cylDiskMeasure Γ₀)
  have h2 := Lp.coeFn_zero (ℂ [×1]→L[ℝ] ℂ) 4 (cylDiskMeasure Γ₀)
  have h3 := Lp.coeFn_zero (ℂ [×2]→L[ℝ] ℂ) 4 (cylDiskMeasure Γ₀)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  simp only [Prod.fst_zero, Prod.snd_zero] at *
  rw [hz1, hz2, hz3]
  simp only [Pi.zero_apply]
  congr 1 <;> ext <;> simp

/-- The first component of `graphDbarMap` at the zero section. -/
private lemma map_zero_fst_ae (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (hm : MemLp (fun z => graphDbarJet Φ Jt Γ₀ z 0 0 0) 4 (cylDiskMeasure Γ₀)) :
    ⇑(graphDbarMap Φ Jt Γ₀ 0).1 =ᵐ[cylDiskMeasure Γ₀]
      fun z => cylWeight Γ₀ z • graphDbarPoint Φ Jt (z, 0, 0) := by
  have hj := jet_zero_ae Φ Jt Γ₀
  have hm1 : MemLp (fun z => (graphDbarJet Φ Jt Γ₀ z 0 0 0).1) 4 (cylDiskMeasure Γ₀) :=
    (ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).comp_memLp' hm
  have hj1 : (fun z => (graphDbarJet Φ Jt Γ₀ z ((0 : CylJet2 Γ₀).1 z)
      ((cylWeight Γ₀ z)⁻¹ • (0 : CylJet2 Γ₀).2.1 z)
      (((cylWeight Γ₀ z)⁻¹) ^ 2 • (0 : CylJet2 Γ₀).2.2 z)).1) =ᵐ[cylDiskMeasure Γ₀]
      fun z => (graphDbarJet Φ Jt Γ₀ z 0 0 0).1 := hj.mono fun z hz => congrArg Prod.fst hz
  have hm2 := hm1.ae_eq hj1.symm
  show ⇑(cylLpOrZero Γ₀ _) =ᵐ[_] _
  unfold cylLpOrZero
  rw [dif_pos hm2]
  exact hm2.coeFn_toLp.trans hj1

private lemma hasDerivAt_line {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (p₀ q : Λ) :
    HasDerivAt (fun t : ℝ => p₀ + t • q) q 0 := by
  have h := HasDerivAt.const_add p₀ (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) q)
  simpa only [id, one_smul] using h

/-- The weighted defect of the zero section is differentiable along a line of parameters. -/
private lemma hasDerivAt_defect (H : V 1 → ℝ) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (Φ : ℂ × ℂ → V 1) (p₀ q : Λ) (z : ℂ) (w : ℝ) :
    HasDerivAt (fun t : ℝ => w • graphDbarPoint Φ (Jtilde H (J (p₀ + t • q))) (z, 0, 0))
      (w • ((fderiv ℝ Φ (z, 0)).inverse (fderiv ℝ (fun p : Λ => J p (proj H (Φ (z, 0)))) p₀ q
        ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
          Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2) 0 := by
  have hg : ∀ t : ℝ, w • graphDbarPoint Φ (Jtilde H (J (p₀ + t • q))) (z, 0, 0) =
      w • (graphDbarPoint Φ (Jtilde H (J p₀)) (z, 0, 0) +
        ((fderiv ℝ Φ (z, 0)).inverse ((J (p₀ + t • q) (proj H (Φ (z, 0))) -
          J p₀ (proj H (Φ (z, 0)))) ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
          Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2) := fun t => by
    rw [graphDbarPoint_jtilde_zero_eq_add H (J (p₀ + t • q)) (J p₀) Φ z 0]
  simp only [hg]
  generalize (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
          Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0)) = pz
  generalize graphDbarPoint Φ (Jtilde H (J p₀)) (z, 0, 0) = g₀
  generalize (fderiv ℝ Φ (z, 0)).inverse = I
  generalize proj H (Φ (z, 0)) = x
  have hJ : HasDerivAt (fun t : ℝ => J (p₀ + t • q) x) (fderiv ℝ (fun p => J p x) p₀ q) 0 := by
    have hd : DifferentiableAt ℝ (fun p => J p x) p₀ :=
      ((hsmooth.comp (contDiff_prodMk_left x)).differentiable (by simp)) _
    have hd' : HasFDerivAt (fun p => J p x) (fderiv ℝ (fun p => J p x) p₀) (p₀ + (0 : ℝ) • q) := by
      rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd' (hasDerivAt_line p₀ q)
  let S : (V 1 →L[ℝ] V 1) →L[ℝ] ℂ := ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp I).comp
    (ContinuousLinearMap.apply ℝ (V 1) pz)
  have h1 : HasDerivAt (fun t : ℝ => S (J (p₀ + t • q) x - J p₀ x))
      (S (fderiv ℝ (fun p => J p x) p₀ q)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) S.hasFDerivAt (HasDerivAt.sub_const (J p₀ x) hJ)
  exact HasDerivAt.const_smul w (HasDerivAt.const_add g₀ h1)

end KUNP

open KUNP in
set_option maxHeartbeats 1000000 in
private theorem graphDbarOp_fderiv_parameter_ae_eq_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∀ q : Λ, ⇑((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (q, 0) : CylJet1 Γ₀).1
      =ᵐ[cylDiskMeasure Γ₀] fun z => cylWeight Γ₀ z •
        ((fderiv ℝ Φ (z, 0)).inverse (fderiv ℝ (fun p : Λ => J p (proj H (Φ (z, 0)))) p₀ q
          ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2 := by
  intro q
  obtain ⟨U₁, hU₁, hm₁, hF, -⟩ := graphDbarOp_contDiffOn_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨U₂, hU₂, hm₂, hB⟩ := graphDbarMap_mem_cylW1p_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨r, hr, hmem, -⟩ := graphDbarJet_zero_section_contDiffOn_puncturedDisk H hH e ρ he z₀ hz₀
    C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  have hD : HasFDerivAt (graphDbarOp H J Φ Γ₀)
      (fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) ((p₀, 0) : Λ × cylW2p Γ₀) :=
    ((hF.contDiffAt (hU₁.mem_nhds hm₁)).differentiableAt (by simp)).hasFDerivAt
  let ℓc : ℝ → Λ × cylW2p Γ₀ := fun t => (p₀ + t • q, 0)
  have hℓ0 : ℓc 0 = (p₀, 0) := by simp [ℓc]
  have hℓc : HasDerivAt ℓc (q, 0) 0 := by
    exact HasDerivAt.prodMk (hasDerivAt_line p₀ q) (hasDerivAt_const _ _)
  let pr : cylW1p Γ₀ →L[ℝ] CylLp Γ₀ ℂ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (cylW1p Γ₀).subtypeL
  have hγ : HasDerivAt (fun t => pr (graphDbarOp H J Φ Γ₀ (ℓc t)))
      (pr (fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀) (q, 0))) 0 := by
    have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hℓ0]; exact hD) hℓc
    exact pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), ℓc t ∈ U₂ ∧ p₀ + t • q ∈ ball p₀ r := by
    have hc : ContinuousAt ℓc 0 := hℓc.continuousAt
    have hc1 : ContinuousAt (fun t : ℝ => p₀ + t • q) 0 := by fun_prop
    refine (hc.eventually_mem (by rw [hℓ0]; exact hU₂.mem_nhds hm₂)).and
      (hc1.eventually_mem ?_)
    simpa using ball_mem_nhds p₀ hr
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff.1 hnhds
  refine ae_eq_of_hasDerivAt _ _ hγ s hs
    (fun t z => cylWeight Γ₀ z • graphDbarPoint Φ (Jtilde H (J (p₀ + t • q))) (z, 0, 0)) ?_ _
    (Eventually.of_forall fun z => ?_)
  · intro t ht
    obtain ⟨h1, h2⟩ := hsb (y := t) (by simpa [Real.dist_eq] using ht)
    have h3 : pr (graphDbarOp H J Φ Γ₀ (ℓc t)) =
        (graphDbarMap Φ (Jtilde H (J (p₀ + t • q))) Γ₀ 0).1 := by
      have h4 : ((graphDbarOp H J Φ Γ₀ (ℓc t) : cylW1p Γ₀) : CylJet1 Γ₀) =
          graphDbarMap Φ (Jtilde H (J (p₀ + t • q))) Γ₀ ((0 : cylW2p Γ₀) : CylJet2 Γ₀) := by
        rw [graphDbarOp, dif_pos (hB _ h1)]
      exact congrArg Prod.fst h4
    show ⇑(pr (graphDbarOp H J Φ Γ₀ (ℓc t))) =ᵐ[_] _
    rw [h3]
    exact map_zero_fst_ae Φ _ Γ₀ (hmem _ h2)
  · exact hasDerivAt_defect H J hsmooth Φ p₀ q z (cylWeight Γ₀ z)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∀ q : Λ, ⇑((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (q, 0) : CylJet1 Γ₀).1
      =ᵐ[cylDiskMeasure Γ₀] fun z => cylWeight Γ₀ z •
        ((fderiv ℝ Φ (z, 0)).inverse (fderiv ℝ (fun p : Λ => J p (proj H (Φ (z, 0)))) p₀ q
          ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2 :=
  graphDbarOp_fderiv_parameter_ae_eq_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the derivative at `(p₀, 0)` of the graph
Cauchy–Riemann operator in a parameter direction `q`. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`graphDbarOp_contDiffOn_puncturedDisk`, and `Φ` a graph chart of width `c` around `(Γ₀, u₀)`.
Then the `L⁴` component of the derivative in the direction `(q, 0)` is, almost everywhere,
`w(z)` times the second component of `DΦ(z, 0)⁻¹ ((∂_q J)(x) π)`, where `w = cylWeight Γ₀`,
`x = proj H (Φ (z, 0))` and `π = (J̃_{id} - J̃_0)(Φ (z, 0)) (DΦ(z, 0) (1, 0))` is the `ξ`-part of `∂ₛu₀`. -/
theorem graphDbarOp_fderiv_parameter_ae_eq_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∀ q : Λ, ⇑((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (q, 0) : CylJet1 Γ₀).1
      =ᵐ[cylDiskMeasure Γ₀] fun z => cylWeight Γ₀ z •
        ((fderiv ℝ Φ (z, 0)).inverse (fderiv ℝ (fun p : Λ => J p (proj H (Φ (z, 0)))) p₀ q
          ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2 := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
