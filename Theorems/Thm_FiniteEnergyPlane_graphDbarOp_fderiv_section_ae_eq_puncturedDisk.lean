import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Theorems.Thm_FiniteEnergyPlane_graphDbarOp_contDiffOn_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_graphDbarMap_mem_cylW1p_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_isOpen_forall_memLp_graphDbarJet_puncturedDisk
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.Deriv.Slope

section




/-! # The structure of a graph chart in product coordinates -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace SOP

/-- `DΦ⁻¹ ∘ Jt(Φ) ∘ DΦ` at `q`. -/
private def cj (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (q : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (fderiv ℝ Φ q).inverse.comp ((Jt (Φ q)).comp (fderiv ℝ Φ q))

private lemma isInvertible_of_bijective {D : (ℂ × ℂ) →L[ℝ] V 1} (h : Function.Bijective D) :
    D.IsInvertible :=
  ⟨(LinearEquiv.ofBijective D.toLinearMap h).toContinuousLinearEquiv, rfl⟩

private lemma inverse_apply {D : (ℂ × ℂ) →L[ℝ] V 1} (h : Function.Bijective D) (x : ℂ × ℂ) :
    D.inverse (D x) = x := by
  obtain ⟨e, rfl⟩ := isInvertible_of_bijective h
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply x

private lemma apply_inverse {D : (ℂ × ℂ) →L[ℝ] V 1} (h : Function.Bijective D) (x : V 1) :
    D (D.inverse x) = x := by
  obtain ⟨e, rfl⟩ := isInvertible_of_bijective h
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply x

/-- `(A, y) ↦ A⁻¹ ∘ Jt y ∘ A` is smooth at invertible `A`. -/
private lemma contDiffAt_conj (Jt : V 1 → V 1 →L[ℝ] V 1) {A : (ℂ × ℂ) →L[ℝ] V 1} {y : V 1}
    (hA : A.IsInvertible) (hJ : ContDiffAt ℝ ∞ Jt y) :
    ContDiffAt ℝ ∞ (fun p : ((ℂ × ℂ) →L[ℝ] V 1) × V 1 =>
      p.1.inverse.comp ((Jt p.2).comp p.1)) (A, y) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ((ℂ × ℂ) →L[ℝ] V 1) × V 1 => p.1.inverse) (A, y) :=
    ContDiffAt.comp (A, y) (g := ContinuousLinearMap.inverse) (f := Prod.fst)
      hA.contDiffAt_map_inverse contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : ((ℂ × ℂ) →L[ℝ] V 1) × V 1 => Jt p.2) (A, y) :=
    ContDiffAt.comp (A, y) (g := Jt) (f := Prod.snd) hJ contDiffAt_snd
  exact h1.clm_comp (h2.clm_comp contDiffAt_fst)

private lemma contDiffAt_cj (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (q : ℂ × ℂ)
    (hΦ : ContDiffAt ℝ ∞ Φ q) (hb : Function.Bijective (fderiv ℝ Φ q))
    (hJ : ContDiffAt ℝ ∞ Jt (Φ q)) : ContDiffAt ℝ ∞ (cj Φ Jt) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q => (fderiv ℝ Φ q, Φ q)) q :=
    (hΦ.fderiv_right (m := ∞) (by simp)).prodMk hΦ
  exact ContDiffAt.comp q (contDiffAt_conj Jt (isInvertible_of_bijective hb) hJ) h1

private lemma graphDbarPoint_eq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z b : ℂ)
    (P : ℂ [×1]→L[ℝ] ℂ) : graphDbarPoint Φ Jt (z, b, P) =
      (cj Φ Jt (z, b) (1, P ![1])).2 - P ![(cj Φ Jt (z, b) (1, P ![1])).1] := by
  simp only [graphDbarPoint, cj, ContinuousLinearMap.comp_apply, continuousMultilinearCurryFin1_apply]
  have h : ∀ a : ℂ, (Fin.snoc 0 a : Fin 1 → ℂ) = ![a] := fun a => by
    ext i; fin_cases i; rfl
  simp only [h]

/-- The zero section is holomorphic: `cj (1, 0) = (i, 0)`. -/
private lemma cj_one (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (u₀ : ℂ → V 1) (z : ℂ)
    (hd : DifferentiableAt ℝ Φ (z, 0)) (hb : Function.Bijective (fderiv ℝ Φ (z, 0)))
    (hev : (fun z' => Φ (z', 0)) =ᶠ[𝓝 z] u₀)
    (hJ : (Jt (u₀ z)).comp (Jt (u₀ z)) = -ContinuousLinearMap.id ℝ (V 1))
    (hu : JHolomorphic.dbarJ Jt u₀ z = 0) : cj Φ Jt (z, 0) (1, 0) = (Complex.I, 0) := by
  have hc : HasFDerivAt (fun z' => Φ (z', 0))
      ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z :=
    HasFDerivAt.comp z hd.hasFDerivAt (hasFDerivAt_prodMk_left z 0)
  have hu' := hc.congr_of_eventuallyEq hev.symm
  have hdu : ∀ a : ℂ, fderiv ℝ u₀ z a = fderiv ℝ Φ (z, 0) (a, 0) := fun a => by
    rw [hu'.fderiv]; rfl
  rw [JHolomorphic.dbarJ, hdu, hdu] at hu
  have hJI : Jt (u₀ z) (fderiv ℝ Φ (z, 0) (1, 0)) = fderiv ℝ Φ (z, 0) (Complex.I, 0) := by
    have h1 := eq_neg_of_add_eq_zero_left hu
    have h2 := congrArg (fun T : V 1 →L[ℝ] V 1 => T (fderiv ℝ Φ (z, 0) (Complex.I, 0))) hJ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply] at h2
    rw [h1, map_neg, h2, neg_neg]
  have h0 : Φ (z, 0) = u₀ z := hev.self_of_nhds
  simp only [cj, ContinuousLinearMap.comp_apply]
  rw [h0, hJI, inverse_apply hb]

private lemma cj_sq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (q : ℂ × ℂ)
    (hb : Function.Bijective (fderiv ℝ Φ q))
    (hJ : (Jt (Φ q)).comp (Jt (Φ q)) = -ContinuousLinearMap.id ℝ (V 1)) (x : ℂ × ℂ) :
    cj Φ Jt q (cj Φ Jt q x) = -x := by
  have h2 := congrArg (fun T : V 1 →L[ℝ] V 1 => T (fderiv ℝ Φ q x)) hJ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply] at h2
  simp only [cj, ContinuousLinearMap.comp_apply]
  rw [apply_inverse hb, h2, map_neg, inverse_apply hb]

/-- Derivative of the defect along a line through the zero section. -/
private lemma hasDerivAt_line (M : ℂ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) (hM : DifferentiableAt ℝ M 0)
    (h0 : M 0 (1, 0) = (Complex.I, 0)) (b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) :
    HasDerivAt (fun t : ℝ => (M (t • b) (1, (t • P) ![1])).2 -
        (t • P) ![(M (t • b) (1, (t • P) ![1])).1])
      ((M 0 (0, P ![1])).2 - P ![Complex.I] + fderiv ℝ (fun b' => (M b' (1, 0)).2) 0 b) 0 := by
  let Q : ℂ →L[ℝ] ℂ := continuousMultilinearCurryFin1 ℝ ℂ ℂ P
  have hQ : ∀ a, P ![a] = Q a := fun a => by
    simp only [Q, continuousMultilinearCurryFin1_apply]
    congr 1; ext i; fin_cases i; rfl
  simp only [ContinuousMultilinearMap.smul_apply, hQ]
  have hl : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa only [id, one_smul] using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) b
  have hm : HasDerivAt (fun t : ℝ => M (t • b)) (fderiv ℝ M 0 b) 0 := by
    have h : HasFDerivAt M (fderiv ℝ M 0) ((0 : ℝ) • b) := by
      rw [zero_smul]; exact hM.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h hl
  have hv : HasDerivAt (fun t : ℝ => ((1 : ℂ), t • Q 1)) ((0 : ℂ), Q 1) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_const _ _) ?_
    simpa only [id, one_smul] using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (Q 1)
  have hy := HasDerivAt.clm_apply hm hv
  simp only [zero_smul] at hy
  have hy2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt hy
  have hy1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (Q.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt hy
  have hy3 := HasDerivAt.smul (hasDerivAt_id (0 : ℝ)) hy1
  have hB : fderiv ℝ (fun b' => (M b' (1, 0)).2) 0 b = (fderiv ℝ M 0 b (1, 0)).2 := by
    have h := (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.apply ℝ (ℂ × ℂ)
      ((1, 0) : ℂ × ℂ))).hasFDerivAt (x := M 0)).comp (0 : ℂ) hM.hasFDerivAt
    have h' : HasFDerivAt (fun b' => (M b' (1, 0)).2) _ 0 := h
    rw [h'.fderiv]; rfl
  have hfin : HasDerivAt (fun t : ℝ => (M (t • b) (1, t • Q 1)).2 -
      t • Q (M (t • b) (1, t • Q 1)).1) _ 0 := HasDerivAt.sub hy2 hy3
  rw [hB]
  convert hfin using 1
  simp [h0]
  ring

/-- The zeroth-order coefficient. -/
private def Bcl (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse (Jt (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0

private lemma contDiffAt_Bcl (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z : ℂ)
    (h : ContDiffAt ℝ ∞ (cj Φ Jt) (z, 0)) : ContDiffAt ℝ ∞ (Bcl Φ Jt) z := by
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun z b : ℂ => (cj Φ Jt (z, b) (1, 0)).2) (z, 0) :=
    contDiffAt_snd.comp _ (h.clm_apply contDiffAt_const)
  exact ContDiffAt.fderiv (m := ∞) (n := ∞) (f := fun z b : ℂ => (cj Φ Jt (z, b) (1, 0)).2)
    (g := fun _ => (0 : ℂ)) h1 contDiffAt_const (by simp)

end SOP

end

end FiniteEnergyPlane

/-! # Derivative of the graph operator in the section direction -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

namespace SOPF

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

private lemma ae_mem (Γ₀ : Finset ℂ) : ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
  have h1 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    have ha : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 :=
      ae_restrict_mem measurableSet_ball
    have hb : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∉ (Γ₀ : Set ℂ) := by
      have hc : (volume : Measure ℂ) (Γ₀ : Set ℂ) = 0 := (Γ₀.finite_toSet).measure_zero _
      exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hc)
    filter_upwards [ha, hb] with z hz1 hz2 using ⟨hz1, hz2⟩
  exact (withDensity_absolutelyContinuous _ _).ae_le h1

/-- The first component of `graphDbarMap` at a multiple of `y`. -/
private lemma map_smul_fst_ae (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (y : CylJet2 Γ₀) (t : ℝ)
    (hm : MemLp (fun z => graphDbarJet Φ Jt Γ₀ z ((t • y).1 z)
      ((cylWeight Γ₀ z)⁻¹ • (t • y).2.1 z) (((cylWeight Γ₀ z)⁻¹) ^ 2 • (t • y).2.2 z)) 4
      (cylDiskMeasure Γ₀)) :
    ⇑(graphDbarMap Φ Jt Γ₀ (t • y)).1 =ᵐ[cylDiskMeasure Γ₀] fun z => cylWeight Γ₀ z •
      graphDbarPoint Φ Jt (z, t • y.1 z, t • ((cylWeight Γ₀ z)⁻¹ • y.2.1 z)) := by
  have hm1 := (ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).comp_memLp' hm
  have hm2 : MemLp (fun z => (graphDbarJet Φ Jt Γ₀ z ((t • y).1 z)
      ((cylWeight Γ₀ z)⁻¹ • (t • y).2.1 z) (((cylWeight Γ₀ z)⁻¹) ^ 2 • (t • y).2.2 z)).1) 4
      (cylDiskMeasure Γ₀) := hm1
  show ⇑(cylLpOrZero Γ₀ _) =ᵐ[_] _
  unfold cylLpOrZero
  rw [dif_pos hm2]
  refine hm2.coeFn_toLp.trans ?_
  filter_upwards [Lp.coeFn_smul t y.1, Lp.coeFn_smul t y.2.1] with z h1 h2
  show cylWeight Γ₀ z • graphDbarPoint Φ Jt (z, (t • y.1) z, (cylWeight Γ₀ z)⁻¹ • (t • y.2.1) z) = _
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_comm ((cylWeight Γ₀ z)⁻¹) t]

end SOPF

open SOPF SOP in
set_option maxHeartbeats 1000000 in
private theorem graphDbarOp_fderiv_section_ae_eq_puncturedDisk_aux (H : V 1 → ℝ)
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
    ∀ x : cylW2p Γ₀, ⇑((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (0, x) : CylJet1 Γ₀).1
      =ᵐ[cylDiskMeasure Γ₀] fun z =>
        ((fderiv ℝ Φ (z, 0)).inverse (Jtilde H (J p₀) (Φ (z, 0))
        (fderiv ℝ Φ (z, 0) (0, (x : CylJet2 Γ₀).2.1 z ![1])))).2 -
        (x : CylJet2 Γ₀).2.1 z ![Complex.I] +
      cylWeight Γ₀ z • (fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H (J p₀) (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
        ((x : CylJet2 Γ₀).1 z) := by
  intro x
  obtain ⟨U₁, hU₁, hm₁, hF, -⟩ := graphDbarOp_contDiffOn_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨U₂, hU₂, hm₂, hB⟩ := graphDbarMap_mem_cylW1p_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨U₃, hU₃, hm₃, hM⟩ := exists_isOpen_forall_memLp_graphDbarJet_puncturedDisk H hH e ρ he z₀
    hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  have hD : HasFDerivAt (graphDbarOp H J Φ Γ₀)
      (fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) ((p₀, 0) : Λ × cylW2p Γ₀) :=
    ((hF.contDiffAt (hU₁.mem_nhds hm₁)).differentiableAt (by simp)).hasFDerivAt
  let ℓc : ℝ → Λ × cylW2p Γ₀ := fun t => (p₀, t • x)
  have hℓ0 : ℓc 0 = (p₀, 0) := by simp [ℓc]
  have hℓc : HasDerivAt ℓc (0, x) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_const _ _) ?_
    simpa only [id, one_smul] using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) x
  let pr : cylW1p Γ₀ →L[ℝ] CylLp Γ₀ ℂ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (cylW1p Γ₀).subtypeL
  have hγ : HasDerivAt (fun t => pr (graphDbarOp H J Φ Γ₀ (ℓc t)))
      (pr (fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀) (0, x))) 0 := by
    have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hℓ0]; exact hD) hℓc
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) pr.hasFDerivAt h2
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), ℓc t ∈ U₂ ∧ ℓc t ∈ U₃ := by
    have hc : ContinuousAt ℓc 0 := hℓc.continuousAt
    exact (hc.eventually_mem (by rw [hℓ0]; exact hU₂.mem_nhds hm₂)).and
      (hc.eventually_mem (by rw [hℓ0]; exact hU₃.mem_nhds hm₃))
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff.1 hnhds
  refine ae_eq_of_hasDerivAt _ _ hγ s hs
    (fun t z => cylWeight Γ₀ z • graphDbarPoint Φ (Jtilde H (J p₀))
      (z, t • (x : CylJet2 Γ₀).1 z, t • ((cylWeight Γ₀ z)⁻¹ • (x : CylJet2 Γ₀).2.1 z))) ?_ _ ?_
  · intro t ht
    obtain ⟨h1, h2⟩ := hsb (y := t) (by simpa [Real.dist_eq] using ht)
    have h3 : pr (graphDbarOp H J Φ Γ₀ (ℓc t)) =
        (graphDbarMap Φ (Jtilde H (J p₀)) Γ₀ (t • (x : CylJet2 Γ₀))).1 := by
      have h4 : ((graphDbarOp H J Φ Γ₀ (ℓc t) : cylW1p Γ₀) : CylJet1 Γ₀) =
          graphDbarMap Φ (Jtilde H (J p₀)) Γ₀ ((t • x : cylW2p Γ₀) : CylJet2 Γ₀) := by
        rw [graphDbarOp, dif_pos (hB _ h1)]
      exact congrArg Prod.fst h4
    show ⇑(pr (graphDbarOp H J Φ Γ₀ (ℓc t))) =ᵐ[_] _
    rw [h3]
    have hm := hM _ h2
    have hc1 : (ℓc t).1 = p₀ := rfl
    have hc2 : ((ℓc t).2 : CylJet2 Γ₀) = t • (x : CylJet2 Γ₀) := rfl
    rw [hc1, hc2] at hm
    exact map_smul_fst_ae Φ (Jtilde H (J p₀)) Γ₀ (x : CylJet2 Γ₀) t hm
  · obtain ⟨hc, R, hR, hΦs, hbij, hΦ0, -⟩ := id hΦ
    obtain ⟨⟨hOo, hJs, hJsq⟩, -⟩ := jtilde_isAlmostComplexOn H hH (J p₀) (hcomp p₀ hp₀)
    have hDo : IsOpen (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
    have hΩo : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
    have h0c : (0 : ℂ) ∈ ball (0 : ℂ) c := mem_ball_self hc
    filter_upwards [ae_mem Γ₀] with z hz
    have hzD : z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := ⟨ball_subset_ball hR.le hz.1, hz.2⟩
    have hΦat : ContDiffAt ℝ ∞ Φ (z, 0) :=
      hΦs.contDiffAt ((hDo.prod isOpen_ball).mem_nhds ⟨hzD, h0c⟩)
    have hcj := contDiffAt_cj Φ (Jtilde H (J p₀)) _ hΦat (hbij z hzD 0 h0c).2
      (hJs.contDiffAt (hOo.mem_nhds (hbij z hzD 0 h0c).1))
    have hev : (fun z' => Φ (z', 0)) =ᶠ[𝓝 z] u₀ :=
      Filter.eventually_of_mem (hΩo.mem_nhds hz) fun z' hz' =>
        hΦ0 z' ⟨ball_subset_closedBall hz'.1, hz'.2⟩
    have hsq := hJsq _ (hbij z hzD 0 h0c).1
    have h1 := cj_one Φ (Jtilde H (J p₀)) u₀ z (hΦat.differentiableAt (by simp))
      (hbij z hzD 0 h0c).2 hev (by rw [← hev.self_of_nhds]; exact hsq) (hu₀.2.2.2.1 z hz).2
    have hMd : DifferentiableAt ℝ (fun b : ℂ => cj Φ (Jtilde H (J p₀)) (z, b)) 0 :=
      DifferentiableAt.comp (0 : ℂ) (g := cj Φ (Jtilde H (J p₀))) (f := fun b : ℂ => (z, b))
        (hcj.differentiableAt (by simp)) (by fun_prop)
    have hw : cylWeight Γ₀ z ≠ 0 := by
      unfold cylWeight
      refine Finset.prod_ne_zero_iff.2 fun w hw => norm_ne_zero_iff.2 (sub_ne_zero.2 ?_)
      rintro rfl; exact hz.2 hw
    generalize (x : CylJet2 Γ₀).1 z = b
    generalize (x : CylJet2 Γ₀).2.1 z = X
    have key := HasDerivAt.const_smul (cylWeight Γ₀ z) (hasDerivAt_line
      (fun b : ℂ => cj Φ (Jtilde H (J p₀)) (z, b)) hMd h1 b ((cylWeight Γ₀ z)⁻¹ • X))
    simp only [graphDbarPoint_eq]
    refine HasDerivAt.congr_deriv key ?_
    rw [smul_add, smul_sub]
    congr 1
    congr 1
    · show cylWeight Γ₀ z • (cj Φ (Jtilde H (J p₀)) (z, 0) (0, (cylWeight Γ₀ z)⁻¹ • X ![1])).2 =
        (cj Φ (Jtilde H (J p₀)) (z, 0) (0, X ![1])).2
      have : ((0, (cylWeight Γ₀ z)⁻¹ • X ![1]) : ℂ × ℂ) = (cylWeight Γ₀ z)⁻¹ • (0, X ![1]) := by
        simp
      rw [this, map_smul, Prod.smul_snd, smul_smul, mul_inv_cancel₀ hw, one_smul]
    · rw [ContinuousMultilinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hw, one_smul]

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
    ∀ x : cylW2p Γ₀, ⇑((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (0, x) : CylJet1 Γ₀).1
      =ᵐ[cylDiskMeasure Γ₀] fun z =>
        ((fderiv ℝ Φ (z, 0)).inverse (Jtilde H (J p₀) (Φ (z, 0))
        (fderiv ℝ Φ (z, 0) (0, (x : CylJet2 Γ₀).2.1 z ![1])))).2 -
        (x : CylJet2 Γ₀).2.1 z ![Complex.I] +
      cylWeight Γ₀ z • (fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H (J p₀) (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
        ((x : CylJet2 Γ₀).1 z) :=
  graphDbarOp_fderiv_section_ae_eq_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the derivative at `(p₀, 0)` of the graph
Cauchy–Riemann operator in a section direction. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`graphDbarOp_contDiffOn_puncturedDisk`, and `Φ` a graph chart of width `c` around `(Γ₀, u₀)`.
For `x = (v, w Dv, w² D²v) ∈ cylW2p Γ₀`, `w = cylWeight Γ₀`, the `L⁴` component of the derivative in the direction
`(0, x)` is, almost everywhere, `E z (w Dv 1) - w Dv i + w B z v`. Here `E z a` is the second component of
`DΦ(z, 0)⁻¹ J̃(Φ (z, 0)) DΦ(z, 0) (0, a)`, and `B z` is the derivative at `b = 0` of the second component
of `DΦ(z, b)⁻¹ J̃(Φ (z, b)) DΦ(z, b) (1, 0)`, with `J̃ = Jtilde H (J p₀)`. -/
theorem graphDbarOp_fderiv_section_ae_eq_puncturedDisk (H : V 1 → ℝ)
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
    ∀ x : cylW2p Γ₀, ⇑((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (0, x) : CylJet1 Γ₀).1
      =ᵐ[cylDiskMeasure Γ₀] fun z =>
        ((fderiv ℝ Φ (z, 0)).inverse (Jtilde H (J p₀) (Φ (z, 0))
        (fderiv ℝ Φ (z, 0) (0, (x : CylJet2 Γ₀).2.1 z ![1])))).2 -
        (x : CylJet2 Γ₀).2.1 z ![Complex.I] +
      cylWeight Γ₀ z • (fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H (J p₀) (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
        ((x : CylJet2 Γ₀).1 z) := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
