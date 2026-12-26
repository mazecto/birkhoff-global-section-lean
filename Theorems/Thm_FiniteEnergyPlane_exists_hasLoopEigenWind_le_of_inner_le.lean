import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_CauchyRiemannIndex_fundamentalSolution_existsUnique
import Theorems.Thm_FiniteEnergyPlane_exists_angle_fundamentalSolution
import Theorems.Thm_FiniteEnergyPlane_exists_isLoopEigen_hasLoopEigenWind_of_extremal_angle
import Mathlib

section




namespace FiniteEnergyPlane

open Matrix Filter Topology ComplexConjugate
open scoped Real ContDiff

namespace CJW

private lemma cmp (f g f' g' : ℝ → ℂ) (θf θg : ℝ → ℝ) (hθf : Continuous θf) (hθg : Continuous θg)
    (hf0 : ∀ t, f t ≠ 0) (hg0 : ∀ t, g t ≠ 0)
    (hf : ∀ t, f t = (‖f t‖ : ℂ) * Complex.exp (θf t * Complex.I))
    (hg : ∀ t, g t = (‖g t‖ : ℂ) * Complex.exp (θg t * Complex.I))
    (h0 : θf 0 = θg 0) (hfd : ∀ t, HasDerivAt f (f' t) t) (hgd : ∀ t, HasDerivAt g (g' t) t)
    (hs : ∀ (t c : ℝ), 0 < c → f t = c * g t → (conj (g' t) * f t + conj (g t) * f' t).im < 0) :
    θf 1 ≤ θg 1 := by
  by_contra hcon
  push_neg at hcon
  set φ : ℝ → ℝ := fun t => θf t - θg t with hφ
  have hφc : Continuous φ := hθf.sub hθg
  set w : ℝ → ℝ := fun t => (conj (g t) * f t).im with hw
  have hwφ : ∀ t, w t = ‖g t‖ * ‖f t‖ * Real.sin (φ t) := by
    intro t
    have h1 : conj (g t) * f t = ((‖g t‖ * ‖f t‖ : ℝ) : ℂ) * Complex.exp ((φ t : ℝ) * Complex.I) := by
      conv_lhs => rw [hf t, hg t]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have : Complex.exp ((φ t : ℝ) * Complex.I) = Complex.exp (θg t * -Complex.I) * Complex.exp (θf t * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; simp only [hφ]; push_cast; ring
      rw [this]; push_cast; ring
    show (conj (g t) * f t).im = _
    rw [h1, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hwd : ∀ t, HasDerivAt w (conj (g' t) * f t + conj (g t) * f' t).im t := by
    intro t
    have h1 : HasDerivAt (fun t => conj (g t)) (conj (g' t)) t := (hgd t).star
    have h2 := h1.mul (hfd t)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2)
  -- the last zero
  set S : Set ℝ := Set.Icc 0 1 ∩ {t | φ t ≤ 0} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le hφc continuous_const)
  have hSn : S.Nonempty := ⟨0, ⟨le_refl _, zero_le_one⟩, by simp [hφ, h0]⟩
  obtain ⟨t₀, ⟨⟨ht0, ht1⟩, htφ⟩, hmax⟩ := hSc.exists_isGreatest hSn
  have ht1' : t₀ < 1 := by
    refine lt_of_le_of_ne ht1 fun h => ?_
    rw [h] at htφ
    have : φ 1 ≤ 0 := htφ
    simp only [hφ] at this; linarith
  have hpos : ∀ t, t₀ < t → t ≤ 1 → 0 < φ t := by
    intro t h1 h2
    by_contra h
    exact absurd (hmax ⟨⟨ht0.trans h1.le, h2⟩, not_lt.1 h⟩) (not_le.2 h1)
  have hev : ∀ᶠ t in 𝓝[>] t₀, t₀ < t ∧ t ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT ht1'] with t ht
    exact ⟨ht.1, ht.2.le⟩
  have hzero : φ t₀ = 0 := by
    refine le_antisymm htφ ?_
    refine ge_of_tendsto (hφc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto φ (𝓝[>] t₀) _) ?_
    filter_upwards [hev] with t ht using (hpos t ht.1 ht.2).le
  have hc : f t₀ = ((‖f t₀‖ / ‖g t₀‖ : ℝ) : ℂ) * g t₀ := by
    have h1 : θf t₀ = θg t₀ := by simp only [hφ] at hzero; linarith
    have h2 : (‖g t₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hg0 t₀)
    conv_lhs => rw [hf t₀, h1]
    conv_rhs => rw [hg t₀]
    rw [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I]
    push_cast
    simp only [Complex.norm_real, norm_norm, mul_one]
    field_simp
  have hneg := hs t₀ _ (div_pos (norm_pos_iff.2 (hf0 t₀)) (norm_pos_iff.2 (hg0 t₀))) hc
  have hw0 : w t₀ = 0 := by rw [hwφ, hzero]; simp
  have hsl := (hasDerivAt_iff_tendsto_slope.1 (hwd t₀)).mono_left
    (nhdsWithin_mono t₀ (fun t (ht : t₀ < t) => ht.ne') : 𝓝[>] t₀ ≤ 𝓝[≠] t₀)
  have h1 := hsl.eventually (gt_mem_nhds hneg)
  have h2 : ∀ᶠ t in 𝓝[>] t₀, φ t < π :=
    (hφc.continuousAt.eventually (gt_mem_nhds (by rw [hzero]; exact Real.pi_pos))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ha, hb, hc1, hc2⟩ := (h1.and (h2.and hev)).exists
  rw [slope_def_field, hw0, sub_zero] at ha
  have h3 : w t < 0 := by
    by_contra h
    exact absurd ha (not_lt.2 (div_nonneg (not_lt.1 h) (sub_pos.2 hc1).le))
  have h4 : 0 < w t := by
    rw [hwφ]
    exact mul_pos (mul_pos (norm_pos_iff.2 (hg0 t)) (norm_pos_iff.2 (hf0 t)))
      (Real.sin_pos_of_pos_of_lt_pi (hpos t hc1 hc2) hb)
  linarith

/-- `vecToC` as a continuous linear map. -/
private noncomputable def cL : CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := vecToC
      map_add' := fun v w => Complex.ext (by simp [vecToC]) (by simp [vecToC])
      map_smul' := fun c v => Complex.ext (by simp [vecToC]) (by simp [vecToC]) }

private lemma cL_ne {v : CauchyRiemannIndex.Vec 1} (h : v ≠ 0) : vecToC v ≠ 0 := by
  intro h'
  apply h
  have h1 : v (Sum.inl 0) = 0 := congrArg Complex.re h'
  have h2 : v (Sum.inr 0) = 0 := congrArg Complex.im h'
  ext i
  rcases i with i | i <;> rw [Subsingleton.elim i 0] <;> assumption

/-- The sign of the derivative of the wedge where the two loops are positively parallel. -/
private lemma sign (S : CauchyRiemannIndex.Mat 1) (ν ν' : ℝ) (hν : ν < ν') (a a' b : CauchyRiemannIndex.Vec 1) (hb : b ≠ 0)
    (h : inner ℝ (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) a') - Matrix.toEuclideanLin S a) a ≤ ν * ‖a‖ ^ 2)
    (c : ℝ) (hc : 0 < c) (hab : vecToC a = c * vecToC b) :
    (conj (vecToC (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1 * (S + ν' • 1)) b)) * vecToC a +
      conj (vecToC b) * vecToC a').im < 0 := by
  have h1 : a (Sum.inl 0) = c * b (Sum.inl 0) := by simpa [vecToC] using congrArg Complex.re hab
  have h2 : a (Sum.inr 0) = c * b (Sum.inr 0) := by simpa [vecToC] using congrArg Complex.im hab
  have hb' : 0 < b (Sum.inl 0) ^ 2 + b (Sum.inr 0) ^ 2 := by
    have := Complex.normSq_pos.2 (cL_ne hb)
    simpa [Complex.normSq_apply, vecToC, sq] using this
  rw [EuclideanSpace.norm_sq_eq] at h
  simp [vecToC, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, PiLp.inner_apply,
    Matrix.J, Matrix.fromBlocks, Matrix.mul_apply, Matrix.one_apply] at h ⊢
  rw [h1, h2] at h ⊢
  set x := b (Sum.inl 0)
  set y := b (Sum.inr 0)
  have key : 0 < c * ((ν' - ν) * (x ^ 2 + y ^ 2)) := by have := sub_pos.2 hν; positivity
  refine lt_of_mul_lt_mul_left (a := c) ?_ hc.le
  nlinarith

private theorem main (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) (ν : ℝ) (k : ℤ)
    (ζ ζ' : ℝ → CauchyRiemannIndex.Vec 1) (hζ : ∀ t, HasDerivAt ζ (ζ' t) t)
    (hk : HasLoopWind (fun t => vecToC (ζ t)) k)
    (hle : ∀ t, inner ℝ (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (ζ' t)) -
      Matrix.toEuclideanLin (Sinf t) (ζ t)) (ζ t) ≤ ν * ‖ζ t‖ ^ 2) :
    ∃ μ ≤ ν, HasLoopEigenWind Sinf μ k := by
  have hpi := Real.pi_pos
  have hcont : ∀ μ : ℝ, Continuous fun t => Sinf t + μ • (1 : CauchyRiemannIndex.Mat 1) :=
    fun μ => hSinf.1.add continuous_const
  choose Ψ hΨ using fun μ =>
    (CauchyRiemannIndex.fundamentalSolution_existsUnique 1 _ (hcont μ)).exists
  obtain ⟨C, θ, hne, hθc, hθ0, hθ2π, hrep, hθ1c, hbd⟩ :=
    exists_angle_fundamentalSolution Sinf hSinf Ψ hΨ
  have hx : ∀ (μ : ℝ) (w : CauchyRiemannIndex.Vec 1) (t : ℝ),
      HasDerivAt (fun t => Matrix.toEuclideanLin (Ψ μ t) w)
        (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1 * (Sinf t + μ • 1))
          (Matrix.toEuclideanLin (Ψ μ t) w)) t := by
    intro μ w t
    let _ : NormedAddCommGroup (CauchyRiemannIndex.Mat 1) := Matrix.normedAddCommGroup
    let _ : NormedSpace ℝ (CauchyRiemannIndex.Mat 1) := Matrix.normedSpace
    let Lw : CauchyRiemannIndex.Mat 1 →ₗ[ℝ] CauchyRiemannIndex.Vec 1 :=
      { toFun := fun N => Matrix.toEuclideanLin N w
        map_add' := fun N N' => by simp
        map_smul' := fun c N => by simp }
    have h := (LinearMap.toContinuousLinearMap Lw).hasFDerivAt.comp_hasDerivAt t ((hΨ μ).2 t)
    refine h.congr_deriv ?_
    show Matrix.toEuclideanLin _ w = _
    rw [Matrix.toLpLin_mul, LinearMap.comp_apply]
  obtain ⟨-, -, hf0, θf, hθf, hf, hfk⟩ := hk
  -- comparison for every larger parameter
  set v : CauchyRiemannIndex.Vec 1 := (‖vecToC (ζ 0)‖)⁻¹ • ζ 0 with hv
  have hn0 : (‖vecToC (ζ 0)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hf0 0)
  have hvC : vecToC v = Complex.exp (θf 0 * Complex.I) := by
    have h1 : vecToC v = ((‖vecToC (ζ 0)‖)⁻¹ : ℝ) • vecToC (ζ 0) := cL.map_smul _ _
    rw [h1, Complex.real_smul]
    have h2 := hf 0
    simp only at h2
    conv_lhs => rw [h2]
    rw [← mul_assoc, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I]
    push_cast
    simp only [Complex.norm_real, norm_norm, mul_one]
    rw [inv_mul_cancel₀ hn0, one_mul]
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hvC
    exact Complex.exp_ne_zero _ (hvC.symm.trans (Complex.ext (by simp [vecToC]) (by simp [vecToC])))
  have hcmp : ∀ ν', ν < ν' → θf 1 ≤ θ ν' (θf 0) 1 := by
    intro ν' hν
    refine cmp (fun t => vecToC (ζ t)) (fun t => vecToC (Matrix.toEuclideanLin (Ψ ν' t) v))
      (fun t => vecToC (ζ' t)) (fun t => vecToC (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1 * (Sinf t + ν' • 1))
          (Matrix.toEuclideanLin (Ψ ν' t) v))) θf (θ ν' (θf 0)) hθf (hθc _ _) hf0
      (fun t => cL_ne (hne ν' t v hv0)) hf (hrep ν' _ v hvC) (hθ0 _ _).symm
      (fun t => cL.hasFDerivAt.comp_hasDerivAt t (hζ t)) (fun t => cL.hasFDerivAt.comp_hasDerivAt t (hx ν' v t)) ?_
    intro t c hc hab
    exact sign (Sinf t) ν ν' hν _ _ _ (hne ν' t v hv0) (hle t) c hc hab
  have hcmp0 : θf 1 ≤ θ ν (θf 0) 1 := by
    have h1 : Continuous fun ν' => θ ν' (θf 0) 1 := hθ1c.comp (continuous_id.prodMk continuous_const)
    refine ge_of_tendsto (h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] ν) _) ?_
    filter_upwards [self_mem_nhdsWithin] with ν' hν' using hcmp ν' hν'
  -- the maximal displacement
  set D : ℝ → ℝ → ℝ := fun μ α => θ μ α 1 - α with hDdef
  have hDc : Continuous fun p : ℝ × ℝ => D p.1 p.2 := hθ1c.sub continuous_snd
  have hDc1 : ∀ μ, Continuous (D μ) := fun μ => hDc.comp (continuous_const.prodMk continuous_id)
  have hDper : ∀ μ, Function.Periodic (D μ) (2 * π) := fun μ α => by
    simp only [hDdef, hθ2π]; ring
  have hred : ∀ μ α, ∃ α' ∈ Set.Icc 0 (2 * π), D μ α = D μ α' := by
    intro μ α
    obtain ⟨y, hy, h⟩ := (hDper μ).exists_mem_Ico₀ (by positivity) α
    exact ⟨y, ⟨hy.1, hy.2.le⟩, h⟩
  have hcpt : IsCompact (Set.Icc (0 : ℝ) (2 * π)) := isCompact_Icc
  have hne' : (Set.Icc (0 : ℝ) (2 * π)).Nonempty := ⟨0, le_refl _, by linarith⟩
  set M : ℝ → ℝ := fun μ => sSup (D μ '' Set.Icc 0 (2 * π)) with hMdef
  have hMc : Continuous M := hcpt.continuous_sSup hDc
  have himc : ∀ μ, IsCompact (D μ '' Set.Icc 0 (2 * π)) := fun μ => hcpt.image (hDc1 μ)
  have hMle : ∀ μ α, D μ α ≤ M μ := by
    intro μ α
    obtain ⟨α', hα', h⟩ := hred μ α
    rw [h]
    exact le_csSup (himc μ).bddAbove (Set.mem_image_of_mem _ hα')
  have hMb : ∀ μ, M μ ≤ μ + C := fun μ =>
    csSup_le (hne'.image _) (by
      rintro _ ⟨α, -, rfl⟩
      show θ μ α 1 - α ≤ μ + C
      linarith [(abs_le.1 (hbd μ α)).2])
  have hMν : 2 * π * k ≤ M ν := by
    have h1 := hMle ν (θf 0)
    simp only [hDdef] at h1
    linarith
  obtain ⟨μ, hμ, hMμ⟩ := intermediate_value_Icc (show min ν (2 * π * k - C) ≤ ν from min_le_left _ _)
    hMc.continuousOn (show (2 * π * k : ℝ) ∈ Set.Icc _ _ from
      ⟨by linarith [hMb (min ν (2 * π * k - C)), min_le_right ν (2 * π * k - C)], hMν⟩)
  obtain ⟨α, -, hα⟩ := (himc μ).sSup_mem (hne'.image _)
  obtain ⟨e, -, he, -⟩ := exists_isLoopEigen_hasLoopEigenWind_of_extremal_angle Sinf hSinf hSinf' μ (Ψ μ) (hΨ μ)
    (θ μ) (hne μ) (hθc μ) (hθ0 μ) (hrep μ) (hθ1c.comp (continuous_const.prodMk continuous_id)) k α
    (show D μ α = 2 * π * k from hα.trans hMμ) (Or.inl fun β => (hMle μ β).trans hMμ.le)
  exact ⟨μ, hμ.2, he⟩

end CJW

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

private theorem solution (Sinf : ℝ → CauchyRiemannIndex.Mat 1)
    (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) (ν : ℝ) (k : ℤ)
    (ζ ζ' : ℝ → CauchyRiemannIndex.Vec 1) (hζ : ∀ t, HasDerivAt ζ (ζ' t) t)
    (hk : HasLoopWind (fun t => vecToC (ζ t)) k)
    (hle : ∀ t, inner ℝ (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (ζ' t)) -
      Matrix.toEuclideanLin (Sinf t) (ζ t)) (ζ t) ≤ ν * ‖ζ t‖ ^ 2) :
    ∃ μ ≤ ν, HasLoopEigenWind Sinf μ k :=
  CJW.main Sinf hSinf hSinf' ν k ζ ζ' hζ hk hle

end

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `S∞` be a smooth loop of symmetric `2 × 2` matrices and `A = -J₀ ∂ₜ - S∞`. If a differentiable loop `ζ` in
`ℝ² \ {0}` of winding number `k` satisfies `⟨A ζ, ζ⟩ ≤ ν ‖ζ‖²` at every `t`, then `A` has an eigenvalue `μ ≤ ν` whose
eigenfunctions have winding number `k`. -/
theorem exists_hasLoopEigenWind_le_of_inner_le (Sinf : ℝ → CauchyRiemannIndex.Mat 1)
    (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) (ν : ℝ) (k : ℤ)
    (ζ ζ' : ℝ → CauchyRiemannIndex.Vec 1) (hζ : ∀ t, HasDerivAt ζ (ζ' t) t)
    (hk : HasLoopWind (fun t => vecToC (ζ t)) k)
    (hle : ∀ t, inner ℝ (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (ζ' t)) -
      Matrix.toEuclideanLin (Sinf t) (ζ t)) (ζ t) ≤ ν * ‖ζ t‖ ^ 2) :
    ∃ μ ≤ ν, HasLoopEigenWind Sinf μ k := by
  first
  | exact _root_.solution Sinf hSinf hSinf' ν k ζ ζ' hζ hk hle
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
