import Mathlib

section




namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private lemma ncl_equiv (V : ℂ) (hV : V ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ q : ℝ × ℝ, L q = q.1 • V + q.2 • (Complex.I * V) := by
  refine ⟨Complex.equivRealProdCLM.symm.trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ V hV).restrictScalars ℝ).toContinuousLinearEquiv, fun q => ?_⟩
  have h : Complex.equivRealProdCLM.symm q = (q.1 : ℂ) + q.2 * Complex.I := by
    apply Complex.ext <;> simp
  rw [ContinuousLinearEquiv.trans_apply, h]
  change V • ((q.1 : ℂ) + q.2 * Complex.I) = _
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- Flow box around a regular point. -/
private theorem ncl_flowBox (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ)
    (hΦ : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (hx : X x ≠ 0) :
    ∃ (h : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (L : (ℝ × ℝ) ≃L[ℝ] ℂ),
      (∀ q, h q = Φ q.1 (x + q.2 • (Complex.I * X x))) ∧ (0 : ℝ × ℝ) ∈ h.source ∧
      (∀ q : ℝ × ℝ, L q = q.1 • X x + q.2 • (Complex.I * X x)) ∧
      HasFDerivAt h.symm (L.symm : ℂ →L[ℝ] ℝ × ℝ) x := by
  obtain ⟨L, hL⟩ := ncl_equiv (X x) hx
  set W := Complex.I * X x with hW
  set P : ℝ × ℝ → ℂ := fun q => Φ q.1 (x + q.2 • W) with hP
  have hPc : ContDiff ℝ 1 P :=
    hΦ.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const)))
  have hP0 : P 0 = x := by simp [hP, hΦ0]
  have hs : HasStrictFDerivAt P (fderiv ℝ P 0) 0 := hPc.contDiffAt.hasStrictFDerivAt (by simp)
  have h1 : fderiv ℝ P 0 (1, 0) = X x := by
    have a : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
    have b := hs.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) a
    have c := hΦd 0 x
    rw [hΦ0] at c
    refine b.unique (c.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp [hP]
  have h2 : fderiv ℝ P 0 (0, 1) = W := by
    have a : HasDerivAt (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id (0 : ℝ))
    have b := hs.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((0, s) : ℝ × ℝ)) a
    have c : HasDerivAt (fun s : ℝ => x + s • W) ((1 : ℝ) • W) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add x
    rw [one_smul] at c
    refine b.unique (c.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp [hP, hΦ0]
  have hD : fderiv ℝ P 0 = (L : ℝ × ℝ →L[ℝ] ℂ) := by
    ext q
    all_goals simp [h1, h2, hL]
  rw [hD] at hs
  refine ⟨hs.toOpenPartialHomeomorph P, L, fun q => rfl, hs.mem_toOpenPartialHomeomorph_source, hL, ?_⟩
  have := hs.to_localInverse.hasFDerivAt
  rw [hP0] at this
  exact this

/-- A curve in an invariant set is tangent to the field at every point that is not interior. -/
private theorem ncl_tangent (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ)
    (hΦ : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (A : Set ℂ) (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) (c : ℝ → ℂ) (hc : Continuous c)
    (hcA : ∀ t, c t ∈ A) (t₀ : ℝ) (hd : DifferentiableAt ℝ c t₀) (hX : X (c t₀) ≠ 0)
    (hint : c t₀ ∉ interior A) : ∃ a : ℝ, deriv c t₀ = a • X (c t₀) := by
  obtain ⟨h, L, hh, h0, hL, hinv⟩ := ncl_flowBox X Φ hΦ hΦ0 hΦd (c t₀) hX
  have hh0 : h 0 = c t₀ := by rw [hh]; simp [hΦ0]
  have hsymm0 : h.symm (c t₀) = 0 := by rw [← hh0]; exact h.left_inv h0
  have hct : c t₀ ∈ h.target := by rw [← hh0]; exact h.map_source h0
  set Y : ℝ → ℝ := fun t => (h.symm (c t)).2 with hY
  have hYd : HasDerivAt Y (L.symm (deriv c t₀)).2 t₀ := by
    have a := hinv.comp_hasDerivAt t₀ hd.hasDerivAt
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ a
  by_contra hcon
  have hm : (L.symm (deriv c t₀)).2 ≠ 0 := by
    intro hm
    apply hcon
    refine ⟨(L.symm (deriv c t₀)).1, ?_⟩
    have := hL (L.symm (deriv c t₀))
    rw [ContinuousLinearEquiv.apply_symm_apply, hm] at this
    simpa using this
  -- a small interval on which the curve stays in the chart
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ t, |t - t₀| ≤ δ → c t ∈ h.target := by
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually (h.open_target.mem_nhds hct))
    exact ⟨δ / 2, by linarith, fun t ht => hb (by rw [Real.dist_eq]; linarith)⟩
  have hYc : ContinuousOn Y (Icc (t₀ - δ) (t₀ + δ)) := by
    refine continuous_snd.comp_continuousOn (h.continuousOn_symm.comp hc.continuousOn fun t ht => ?_)
    exact hδt t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hY0 : Y t₀ = 0 := by simp [hY, hsymm0]
  -- the transversal coordinate covers a neighbourhood of `0`
  have hcov : ∃ ε > 0, ∀ y : ℝ, |y| < ε → ∃ t ∈ Icc (t₀ - δ) (t₀ + δ), Y t = y := by
    have key : ∀ Z : ℝ → ℝ, ContinuousOn Z (Icc (t₀ - δ) (t₀ + δ)) → Z t₀ = 0 →
        (∃ m, 0 < m ∧ HasDerivAt Z m t₀) →
        ∃ ε > 0, ∀ y : ℝ, |y| < ε → ∃ t ∈ Icc (t₀ - δ) (t₀ + δ), Z t = y := by
      rintro Z hZc hZ0 ⟨m, hm, hZd⟩
      have h1 := (hasDerivAt_iff_tendsto_slope.1 hZd).eventually (lt_mem_nhds hm)
      rw [eventually_nhdsWithin_iff] at h1
      obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 h1
      set r := min (η / 2) δ with hr
      have hr0 : 0 < r := lt_min (by linarith) hδ
      have hrη : r < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hrδ : r ≤ δ := min_le_right _ _
      have h2 : 0 < Z (t₀ + r) := by
        have := hb (y := t₀ + r) (by rw [Real.dist_eq]; simpa [abs_of_pos hr0] using hrη) (by simp [hr0.ne'])
        rw [slope_def_field, hZ0, sub_zero, add_sub_cancel_left] at this
        exact (div_pos_iff_of_pos_right hr0).1 this
      have h3 : Z (t₀ - r) < 0 := by
        have := hb (y := t₀ - r) (by rw [Real.dist_eq]; simpa [abs_of_pos hr0] using hrη) (by simp [hr0.ne'])
        rw [slope_def_field, hZ0, sub_zero, show t₀ - r - t₀ = -r by ring] at this
        by_contra hn
        push Not at hn
        have := div_nonpos_of_nonneg_of_nonpos hn (by linarith : -r ≤ 0)
        linarith
      refine ⟨min (Z (t₀ + r)) (-Z (t₀ - r)), lt_min h2 (by linarith), fun y hy => ?_⟩
      have hy' := abs_lt.1 hy
      have hsub : Icc (t₀ - r) (t₀ + r) ⊆ Icc (t₀ - δ) (t₀ + δ) :=
        Icc_subset_Icc (by linarith) (by linarith)
      obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (by linarith : t₀ - r ≤ t₀ + r)
        (hZc.mono hsub) (show y ∈ Icc (Z (t₀ - r)) (Z (t₀ + r)) from
          ⟨by linarith [min_le_right (Z (t₀ + r)) (-Z (t₀ - r))],
            by linarith [min_le_left (Z (t₀ + r)) (-Z (t₀ - r))]⟩)
      exact ⟨t, hsub ht, hty⟩
    rcases hm.lt_or_gt with hneg | hpos
    · obtain ⟨ε, hε, H⟩ := key (fun t => -Y t) hYc.neg (by simp [hY0])
        ⟨_, neg_pos.2 hneg, hYd.neg⟩
      refine ⟨ε, hε, fun y hy => ?_⟩
      obtain ⟨t, ht, hty⟩ := H (-y) (by rwa [abs_neg])
      exact ⟨t, ht, neg_inj.1 hty⟩
    · exact key Y hYc hY0 ⟨_, hpos, hYd⟩
  obtain ⟨ε, hε, hcov⟩ := hcov
  apply hint
  rw [mem_interior_iff_mem_nhds]
  have hU : (Prod.snd ⁻¹' ball (0 : ℝ) ε : Set (ℝ × ℝ)) ∩ h.source ∈ 𝓝 (0 : ℝ × ℝ) :=
    inter_mem (continuous_snd.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : ℝ) hε))
      (h.open_source.mem_nhds h0)
  have himg := h.image_mem_nhds h0 (inter_mem hU univ_mem)
  rw [hh0] at himg
  refine mem_of_superset himg ?_
  rintro _ ⟨q, ⟨⟨hq, -⟩, -⟩, rfl⟩
  obtain ⟨t, ht, hty⟩ := hcov q.2 (by simpa using hq)
  have hctt := hδt t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨s, h1⟩ : ∃ s, c t = Φ s (c t₀ + q.2 • (Complex.I * X (c t₀))) := by
    refine ⟨(h.symm (c t)).1, ?_⟩
    conv_lhs => rw [← h.right_inv hctt, hh]
    rw [show (h.symm (c t)).2 = q.2 from hty]
  have h2 := hA (q.1 - s) _ (hcA t)
  rw [h1, hΦa, sub_add_cancel] at h2
  rw [hh]
  exact h2

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ)
    (hΦ : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (A : Set ℂ) (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) (c : ℝ → ℂ) (hc : Continuous c)
    (hcA : ∀ t, c t ∈ A) (t₀ : ℝ) (hd : DifferentiableAt ℝ c t₀) (hX : X (c t₀) ≠ 0)
    (hint : c t₀ ∉ interior A) : ∃ a : ℝ, deriv c t₀ = a • X (c t₀) :=
  ncl_tangent X Φ hΦ hΦ0 hΦa hΦd A hA c hc hcA t₀ hd hX hint

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `A` be a set invariant under the flow of a planar vector field `X`. A continuous curve in `A` that is differentiable
at a time when it is at a point outside the interior of `A` with `X ≠ 0` has velocity a multiple of `X` there. -/
theorem exists_deriv_eq_smul_of_invariant (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ)
    (hΦ : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (A : Set ℂ) (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) (c : ℝ → ℂ) (hc : Continuous c)
    (hcA : ∀ t, c t ∈ A) (t₀ : ℝ) (hd : DifferentiableAt ℝ c t₀) (hX : X (c t₀) ≠ 0)
    (hint : c t₀ ∉ interior A) : ∃ a : ℝ, deriv c t₀ = a • X (c t₀) := by
  first
  | exact _root_.solution X Φ hΦ hΦ0 hΦa hΦd A hA c hc hcA t₀ hd hX hint
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
