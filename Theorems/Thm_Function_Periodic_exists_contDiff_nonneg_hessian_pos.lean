import Mathlib

section


open Filter Topology Set
open scoped ContDiff

namespace Function.Periodic

/-- second derivative at `p` of a sum of squares of functions vanishing at `p` -/
private theorem ndg_hess_sq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {f : ι → E → ℝ} {g : E → ℝ} {p : E} (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) (h0 : ∀ i, f i p = 0)
    (hg : g =ᶠ[𝓝 p] fun y => ∑ i, f i y ^ 2) (v : E) :
    fderiv ℝ (fderiv ℝ g) p v v = ∑ i, 2 * (fderiv ℝ (f i) p v) ^ 2 := by
  have hd : ∀ i, ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ (f i) y := fun i =>
    ((hf i).eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd2 : ∀ i, DifferentiableAt ℝ (fderiv ℝ (f i)) p := fun i =>
    ((hf i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : fderiv ℝ g =ᶠ[𝓝 p] fun y => ∑ i, (2 * f i y) • fderiv ℝ (f i) y := by
    filter_upwards [hg.eventually_nhds, eventually_all.2 hd] with y hy hy2
    rw [Filter.EventuallyEq.fderiv_eq hy]
    refine HasFDerivAt.fderiv (HasFDerivAt.fun_sum fun i _ => ?_)
    refine ((hy2 i).hasFDerivAt.pow 2).congr_fderiv ?_
    ext w; simp
  rw [h1.fderiv_eq]
  have h2 : HasFDerivAt (fun y => ∑ i, (2 * f i y) • fderiv ℝ (f i) y)
      (∑ i, ((2 * f i p) • fderiv ℝ (fderiv ℝ (f i)) p +
        ((2 : ℝ) • fderiv ℝ (f i) p).smulRight (fderiv ℝ (f i) p))) p :=
    HasFDerivAt.fun_sum fun i _ =>
      (((hd i).self_of_nhds.hasFDerivAt.const_mul 2).smul (hd2 i).hasFDerivAt)
  rw [h2.fderiv]
  simp only [h0, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- a smooth time function near a point of a periodic curve that is injective modulo its period -/
private theorem ndg_time {n : ℕ} {γ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ T) {t₀ : ℝ} (hinj : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t = t₀ + k * T)
    (hd : deriv γ t₀ ≠ 0) :
    ∃ (τ : (Fin n → ℝ) → ℝ) (V : Set (Fin n → ℝ)), IsOpen V ∧ γ t₀ ∈ V ∧
      (∀ y ∈ V, ContDiffAt ℝ ∞ τ y) ∧ τ (γ t₀) = t₀ ∧ ∀ t, γ t ∈ V → γ (τ (γ t)) = γ t := by
  obtain ⟨i, hi⟩ : ∃ i, deriv γ t₀ i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hd (funext hc)
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable (by simp) t).hasDerivAt
  set h : ℝ → ℝ := fun t => γ t i with hh
  have hhc : ContDiff ℝ ∞ h := contDiff_pi.1 hγ i
  have hhd : ∀ t, HasDerivAt h (deriv γ t i) t := fun t => hasDerivAt_pi.1 (hγd t) i
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ := (hhc.contDiffAt (x := t₀)).toOpenPartialHomeomorph h ((hhd t₀).hasFDerivAt_equiv hi) hinf
    with hφ
  have hφc : (φ : ℝ → ℝ) = h := rfl
  have hs0 : t₀ ∈ φ.source :=
    (hhc.contDiffAt (x := t₀)).mem_toOpenPartialHomeomorph_source ((hhd t₀).hasFDerivAt_equiv hi) hinf
  have hdc : Continuous fun t => deriv γ t i :=
    (continuous_apply i).comp (hγ.continuous_deriv (by simp))
  -- the good times near `t₀`
  set O : Set ℝ := φ.source ∩ {t | deriv γ t i ≠ 0} with hO
  have hOo : IsOpen O := φ.open_source.inter (isOpen_ne.preimage hdc)
  have hO0 : t₀ ∈ O := ⟨hs0, hi⟩
  -- the bad times
  set C : Set ℝ := Icc t₀ (t₀ + T) \ ⋃ k : ℤ, (fun t : ℝ => t - k * T) ⁻¹' O with hC
  have hCc : IsCompact C := isCompact_Icc.diff
    (isOpen_iUnion fun k => hOo.preimage (by fun_prop))
  have hCi : γ t₀ ∉ γ '' C := by
    rintro ⟨t, ht, he⟩
    obtain ⟨k, hk⟩ := hinj t he
    refine ht.2 (mem_iUnion.2 ⟨k, ?_⟩)
    simp only [mem_preimage]
    rw [hk, add_sub_cancel_right]; exact hO0
  set V1 : Set (Fin n → ℝ) := (fun y => y i) ⁻¹' (φ.symm.source ∩ φ.symm ⁻¹' O) with hV1
  have hV1o : IsOpen V1 :=
    (φ.symm.isOpen_inter_preimage hOo).preimage (continuous_apply i)
  have hsymm : ∀ t ∈ O, φ.symm (γ t i) = t := fun t ht => φ.left_inv ht.1
  have hmem : ∀ t ∈ O, γ t ∈ V1 := fun t ht => by
    refine ⟨φ.map_source ht.1, ?_⟩
    change φ.symm (γ t i) ∈ O
    rw [hsymm t ht]; exact ht
  refine ⟨fun y => φ.symm (y i), V1 ∩ (γ '' C)ᶜ, hV1o.inter
    (hCc.image hγ.continuous).isClosed.isOpen_compl, ⟨hmem t₀ hO0, hCi⟩, fun y hy => ?_,
    hsymm t₀ hO0, fun t ht => ?_⟩
  · have hy2 : φ.symm (y i) ∈ O := hy.1.2
    have h1 : ContDiffAt ℝ ∞ φ.symm (y i) :=
      φ.contDiffAt_symm_deriv (f₀' := deriv γ (φ.symm (y i)) i) hy2.2 hy.1.1 (hhd _)
        hhc.contDiffAt
    exact ContDiffAt.comp y h1 (contDiff_apply ℝ ℝ i).contDiffAt
  · obtain ⟨s, hs, hst'⟩ := hper.exists_mem_Ico hT t t₀
    have hsC : s ∉ C := fun h => ht.2 ⟨s, h, hst'.symm⟩
    have : s ∈ ⋃ k : ℤ, (fun t : ℝ => t - k * T) ⁻¹' O := by
      by_contra hc
      exact hsC ⟨⟨hs.1, hs.2.le⟩, hc⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    have hk : s - k * T ∈ O := hk
    have he : γ (s - k * T) = γ t := by rw [hper.sub_int_mul_eq, hst']
    change γ (φ.symm (γ t i)) = γ t
    rw [← he, hsymm _ hk]

private theorem exists_contDiff_nonneg_hessian_pos_aux {n : ℕ} {γ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ T) {t₀ : ℝ}
    (hinj : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t = t₀ + k * T) (hd : deriv γ t₀ ≠ 0)
    {F : Set (Fin n → ℝ)} (hF : IsClosed F) (hx : γ t₀ ∉ F) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ t, g (γ t) = 0) ∧ (∀ y ∈ F, g y = 0) ∧
      ∀ v, v ∉ Submodule.span ℝ {deriv γ t₀} → 0 < fderiv ℝ (fderiv ℝ g) (γ t₀) v v := by
  obtain ⟨τ, V, hVo, hV0, hτ, hτ0, hV⟩ := ndg_time hT hγ hper hinj hd
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 (hVo.inter hF.isOpen_compl) (γ t₀) ⟨hV0, hx⟩
  let χ : ContDiffBump (γ t₀) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsupp : tsupport χ ⊆ V ∩ Fᶜ := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrV
  set f : Fin n → (Fin n → ℝ) → ℝ := fun i y => y i - γ (τ y) i with hf
  have hfc : ∀ y ∈ V, ∀ i, ContDiffAt ℝ ∞ (f i) y := fun y hy i =>
    (contDiff_apply ℝ ℝ i).contDiffAt.sub
      (ContDiffAt.comp y (contDiff_pi.1 hγ i).contDiffAt (hτ y hy))
  have hzero : ∀ y, y ∉ tsupport χ → χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  set g : (Fin n → ℝ) → ℝ := fun y => χ y * ∑ i, f i y ^ 2 with hg
  refine ⟨g, ?_, ?_, fun y => ?_, fun t => ?_, fun y hy => ?_, fun v hv => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact χ.contDiffAt.mul (ContDiffAt.sum fun i _ => (hfc y (hsupp hy).1 i).pow 2)
    · have : g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with z hz
        simp [hg, hzero z hz]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · exact χ.hasCompactSupport.mul_right
  · exact mul_nonneg χ.nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · by_cases hy : γ t ∈ tsupport χ
    · have := hV t (hsupp hy).1
      simp [hg, hf, this]
    · simp [hg, hzero _ hy]
  · have : y ∉ tsupport χ := fun h => (hsupp h).2 hy
    simp [hg, hzero _ this]
  · have h0 : ∀ i, f i (γ t₀) = 0 := fun i => by simp [hf, hτ0]
    have hev : g =ᶠ[𝓝 (γ t₀)] fun y => ∑ i, f i y ^ 2 := by
      filter_upwards [Metric.closedBall_mem_nhds (γ t₀) (show 0 < r / 4 by positivity)] with y hy
      simp only [hg]
      rw [χ.one_of_mem_closedBall hy, one_mul]
    rw [ndg_hess_sq (fun i => (hfc _ hV0 i).of_le (WithTop.coe_le_coe.2 le_top)) h0 hev]
    have hτd : HasFDerivAt τ (fderiv ℝ τ (γ t₀)) (γ t₀) :=
      ((hτ _ hV0).differentiableAt (by simp)).hasFDerivAt
    have hfd : ∀ i, fderiv ℝ (f i) (γ t₀) v = v i - fderiv ℝ τ (γ t₀) v * deriv γ t₀ i := by
      intro i
      have h1 : HasDerivAt (fun t => γ t i) (deriv γ t₀ i) (τ (γ t₀)) := by
        rw [hτ0]
        exact hasDerivAt_pi.1 (hγ.differentiable (by simp) t₀).hasDerivAt i
      have h2 := h1.comp_hasFDerivAt (γ t₀) hτd
      have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
        (x := γ t₀) |>.sub h2
      have h4 : HasFDerivAt (f i) _ (γ t₀) := h3
      rw [h4.fderiv]
      simp [mul_comm]
    simp only [hfd]
    by_contra hc
    push Not at hc
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg zero_le_two (sq_nonneg _))).1
      (le_antisymm hc (Finset.sum_nonneg fun i _ => mul_nonneg zero_le_two (sq_nonneg _)))
    refine hv (Submodule.mem_span_singleton.2 ⟨fderiv ℝ τ (γ t₀) v, funext fun i => ?_⟩)
    have := hz i (Finset.mem_univ i)
    have := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left two_ne_zero)
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith

end Function.Periodic

open Function Function.Periodic

private theorem solution {n : ℕ} {γ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ T) {t₀ : ℝ}
    (hinj : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t = t₀ + k * T) (hd : deriv γ t₀ ≠ 0)
    {F : Set (Fin n → ℝ)} (hF : IsClosed F) (hx : γ t₀ ∉ F) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ t, g (γ t) = 0) ∧ (∀ y ∈ F, g y = 0) ∧
      ∀ v, v ∉ Submodule.span ℝ {deriv γ t₀} → 0 < fderiv ℝ (fderiv ℝ g) (γ t₀) v v :=
  exists_contDiff_nonneg_hessian_pos_aux hT hγ hper hinj hd hF hx

end

open Filter Topology Set
open scoped ContDiff

namespace Function.Periodic

/-- Let `γ` be a smooth `T`-periodic curve in `ℝⁿ` that is immersed at `t₀` and passes through `γ t₀` only at the
times `t₀ + kT`, and let `F` be a closed set not containing `γ t₀`. There is a smooth compactly supported
`g ≥ 0` that vanishes on the curve and on `F` and whose Hessian at `γ t₀` is positive on every vector not
tangent to the curve. -/
theorem exists_contDiff_nonneg_hessian_pos {n : ℕ} {γ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ T) {t₀ : ℝ}
    (hinj : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t = t₀ + k * T) (hd : deriv γ t₀ ≠ 0)
    {F : Set (Fin n → ℝ)} (hF : IsClosed F) (hx : γ t₀ ∉ F) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ t, g (γ t) = 0) ∧ (∀ y ∈ F, g y = 0) ∧
      ∀ v, v ∉ Submodule.span ℝ {deriv γ t₀} → 0 < fderiv ℝ (fderiv ℝ g) (γ t₀) v v := by
  first
  | exact _root_.solution hT hγ hper hinj hd hF hx
  | (apply _root_.solution <;> assumption)

end Function.Periodic
