import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_frame_hasLoopEigenWind_of_fderiv_eq_reeb
import Theorems.Thm_FiniteEnergyPlane_exists_limit_tube_crCoeff_graphChart
import Theorems.Thm_FiniteEnergyPlane_sum_hasLoopWind_fibre_graphChart
import Theorems.Thm_FiniteEnergyPlane_exists_isCROperator_graphDbarOp_section_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_tendstoZeroCInfty_comp_periodic

section




/-! # The section derivative of the graph operator is a Cauchy-Riemann operator with index data -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace GEOM

private lemma tz {G : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hG : TendstoZeroCInfty G) {N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ}
    (hN : ContDiff ℝ ∞ N) (hp : Function.Periodic N 1) :
    TendstoZeroCInfty fun p : ℝ × ℝ => (G p).comp (N p.2) := by
  have h := tendstoZeroCInfty_comp_periodic (fun q : ℝ × (ℂ →L[ℝ] ℂ) => q.2.comp (N q.1)) 1 1 1 0 one_pos
    one_pos ((contDiff_snd.clm_comp (hN.comp contDiff_fst)).contDiffOn)
    (fun φ v _ => by show v.comp (N (φ + 1)) = _; rw [hp]) (fun φ => ContinuousLinearMap.zero_comp _)
    G hG
  simpa using h

/-- The orientation passes to the limit. -/
private lemma sign {Γ₀ : Finset ℂ} {σ : ℤ} {E B : ℂ → ℂ →L[ℝ] ℂ} (hEB : IsCRCoeff Γ₀ σ E B) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Γ₀) {Einf : ℝ → ℂ →L[ℝ] ℂ}
    (hsq : ∀ t, (Einf t).comp (Einf t) = -ContinuousLinearMap.id ℝ ℂ)
    (hl : TendstoZeroCInfty (fun p : ℝ × ℝ => E (cylEndAt w₀ p.1 p.2) - Einf p.2)) (t : ℝ) :
    0 < (σ : ℝ) * (Einf t 1).im := by
  obtain ⟨hσ, R, hR, -, -, hE⟩ := hEB
  have hcyl : Tendsto (fun s : ℝ => cylEndAt w₀ s t) atTop (𝓝 w₀) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-(2 * π * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    have h2 : Tendsto (fun s : ℝ => w₀ + ((Real.exp (-(2 * π * s)) : ℝ) : ℂ) *
        Complex.exp (((-(2 * π * t) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (w₀ + ((0 : ℝ) : ℂ) *
        Complex.exp (((-(2 * π * t) : ℝ) : ℂ) * Complex.I))) :=
      tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const _)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
    refine h2.congr fun s => ?_
    simp only [cylEndAt, cwLoop]
    try rfl
    try (push_cast; ring_nf)
  have hne : ∀ s, cylEndAt w₀ s t ≠ w₀ := fun s h => by
    simp only [cylEndAt, cwLoop, add_eq_left] at h
    exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (Complex.exp_ne_zero _) h
  have hev : ∀ᶠ s : ℝ in atTop, cylEndAt w₀ s t ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := by
    have h1 : ((Γ₀.erase w₀ : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 w₀ :=
      (Γ₀.erase w₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hcyl (isOpen_ball.mem_nhds (ball_subset_ball hR.le (hΓ hw₀))), hcyl h1] with s h2 h3
    refine ⟨h2, fun h4 => h3 ?_⟩
    simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff]
    exact ⟨h4, hne s⟩
  have hlim : Tendsto (fun s : ℝ => (σ : ℝ) * (E (cylEndAt w₀ s t) 1).im) atTop (𝓝 ((σ : ℝ) * (Einf t 1).im)) := by
    have h1 : Tendsto (fun s : ℝ => E (cylEndAt w₀ s t)) atTop (𝓝 (Einf t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨S, hS⟩ := hl.2 0 (ε / 2) (half_pos hε)
      refine ⟨S, fun s hs => ?_⟩
      have := hS s hs t
      rw [norm_iteratedFDeriv_zero] at this
      rw [dist_eq_norm]
      exact this.trans_lt (half_lt_self hε)
    exact ((Complex.continuous_im.tendsto _).comp
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.tendsto _ |>.comp h1)).const_mul _
  have h0 : 0 ≤ (σ : ℝ) * (Einf t 1).im := ge_of_tendsto hlim (hev.mono fun s hs => (hE _ hs).2.le)
  refine lt_of_le_of_ne h0 fun h => ?_
  have hσ' : (σ : ℝ) ≠ 0 := by rcases hσ with h | h <;> simp [h]
  have him : (Einf t 1).im = 0 := (mul_eq_zero.1 h.symm).resolve_left hσ'
  have h1 : Einf t 1 = (Einf t 1).re • (1 : ℂ) := by apply Complex.ext <;> simp [him]
  have h2 : Einf t (Einf t 1) = -1 := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (hsq t)
    simpa using this
  rw [h1, map_smul] at h2
  have h3 := congrArg Complex.re h2
  simp at h3
  nlinarith [mul_self_nonneg (Einf t 1).re]

end GEOM

open GEOM in
private theorem graphDbarOp_section_isCROperator_puncturedDisk_aux (H : V 1 → ℝ)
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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∃ (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1)
      (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (d : ℂ → ℤ),
      IsCRCoeff Γ₀ σ E B ∧
      IsCROperator Γ₀ E B ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))) ∧
      (∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀) ∧
        HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀) ∧
        ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (-1) → 0 < μ) ∧
      ∑ w₀ ∈ Γ₀, (σ * d w₀ - 1) ≤ 0 := by
  classical
  have hJ := hcomp p₀ hp₀
  obtain ⟨σ, E, B, hEB, hop, hE, hB, -⟩ := exists_isCROperator_graphDbarOp_section_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  have hΓ := hu₀.1
  have key : ∀ w₀ ∈ Γ₀, ∃ (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (d : ℤ),
      (IsCRAsymptotic E B w₀ S N ∧ HasLoopWind (fun t => N t (EuclideanSpace.single (Sum.inl 0) 1)) d ∧
        ∀ μ : ℝ, HasLoopEigenWind S μ (-1) → 0 < μ) ∧
      ∃ (T : ℝ) (a : ℝ × ℂ → ℝ) (y : ℝ × ℂ → V 1), 0 < T ∧
        ContDiffOn ℝ ∞ a (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧
        (∀ (t : ℝ) (b : ℂ), a (t + 1, b) = a (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
        (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
            ((-(T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, b)‖ < ε) ∧
        HasLoopWind (fun t => xiCoordC H (y (t, 0))
          (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, 1)))) (-(σ * d)) := by
    intro w₀ hw₀
    obtain ⟨Q, hQC, hend⟩ := hend₀ w₀ hw₀
    obtain ⟨c₀, a, y, X, Einf, ⟨hy, hX, hyp, hXp, hyS, hy0, hX0, hyX, hyi⟩, ⟨ha, hap, hconv⟩, hEJ, hEs, hEp, hsq, hl1, hl2⟩ :=
      exists_limit_tube_crCoeff_graphChart H hH (J p₀) hJ e ρ Γ₀ u₀ hΓ hu₀.2.2.2.1 c Φ hΦ σ E B hEB hE hB w₀ hw₀ Q hend
    obtain ⟨S, N, d, hS1, hS2, hN1, hN2, hN3, hEN, hAN, hNd, hyd, hμ⟩ :=
      exists_frame_hasLoopEigenWind_of_fderiv_eq_reeb H hH (J p₀) hJ Q (hQ Q hQC).2 c hΦ.1 c₀ y X hy hX hyp hyS hy0 hX0 hyX hyi
        Einf hEJ σ hEB.1 (sign hEB hΓ hw₀ hsq hl1)
    refine ⟨S, N, d, ⟨⟨hS1, hS2, hN1, hN2, hN3, ?_, ?_⟩, hNd, hμ⟩, Q.T, a, y, Q.T_pos, ha, hy, hap, hyp, hyS, hconv, hyd⟩
    · convert tz hl1 hN1 hN2 using 2 with p
      rw [ContinuousLinearMap.sub_comp, hEN]
    · convert tz hl2 hN1 hN2 using 2 with p
      rw [ContinuousLinearMap.sub_comp, hAN]
  choose! S N d h1 h2 using key
  refine ⟨σ, E, B, S, N, d, hEB, hop, h1, ?_⟩
  have := sum_hasLoopWind_fibre_graphChart H hH e ρ he z₀ hz₀ (J p₀) hJ Γ₀ u₀ hu₀ c Φ hΦ hlift (fun w => -(σ * d w)) h2
  rw [Finset.sum_neg_distrib] at this
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∃ (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1)
      (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (d : ℂ → ℤ),
      IsCRCoeff Γ₀ σ E B ∧
      IsCROperator Γ₀ E B ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))) ∧
      (∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀) ∧
        HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀) ∧
        ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (-1) → 0 < μ) ∧
      ∑ w₀ ∈ Γ₀, (σ * d w₀ - 1) ≤ 0 :=
  graphDbarOp_section_isCROperator_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ hlift

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11 (before Lemma 11.1): at the base point, the partial
derivative in the section variable of the graph Cauchy–Riemann operator of a graph chart around one punctured disk is a
real Cauchy–Riemann operator on the punctured disk. Setting, family `p ↦ J p`, base disk `(p₀, Γ₀, u₀)` and
graph chart `Φ` with a continuous lift of the boundary fibres as in `graphDbarOp_isFredholm_lift_puncturedDisk`.
Then the operator has smooth coefficients `E, B` of some fibre orientation `σ`, and at each
`w₀ ∈ Γ₀` it is asymptotic, in a frame `N_{w₀}`, to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)`. Every eigenvalue of
`-J₀ ∂ₜ - S_{w₀}` of winding number `-1` is positive, and the winding numbers `d w₀` of the first
vectors of the frames satisfy `∑ (σ d w₀ - 1) ≤ 0`. -/
theorem graphDbarOp_section_isCROperator_puncturedDisk (H : V 1 → ℝ)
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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∃ (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1)
      (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (d : ℂ → ℤ),
      IsCRCoeff Γ₀ σ E B ∧
      IsCROperator Γ₀ E B ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))) ∧
      (∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀) ∧
        HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀) ∧
        ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (-1) → 0 < μ) ∧
      ∑ w₀ ∈ Γ₀, (σ * d w₀ - 1) ≤ 0 := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ hlift
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
