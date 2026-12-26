import Mathlib
import Theorems.Thm_TeschlODE_Planar_generalized_poincare_bendixson
import Theorems.Thm_TeschlODE_Planar_intersections_monotone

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

namespace FiniteEnergyPlane

open Metric Set Filter Topology TeschlODE.Planar
open scoped ContDiff NNReal

/-- cluster points of a curve in a compact set form a connected set -/
private lemma ncl_cluster_conn {l : Filter ℝ} [NeBot l]
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) (g : ℝ → ℂ) (hg : Continuous g)
    (K : Set ℂ) (hK : IsCompact K) (hgK : ∀ t, g t ∈ K) :
    IsPreconnected {y | MapClusterPt y l g} := by
  have hcl : IsClosed {y | MapClusterPt y l g} := isClosed_setOf_clusterPt
  have hsub : {y | MapClusterPt y l g} ⊆ K := fun y hy =>
    hK.isClosed.mem_of_mapClusterPt hy (Eventually.of_forall hgK)
  have hc := hK.of_isClosed_subset hcl hsub
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hs ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩
  by_contra hne
  have hd : Disjoint ({y | MapClusterPt y l g} ∩ t) ({y | MapClusterPt y l g} ∩ t') := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, hzt⟩ ⟨-, hzt'⟩
    exact hne ⟨z, hz, hzt, hzt'⟩
  obtain ⟨U, V, hU, hV, hUt, hVt, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hc.inter_right ht) (hc.inter_right ht') hd
  have hev : ∀ᶠ s in l, g s ∈ U ∪ V := by
    have h1 := hK.tendsto_nhdsSet_of_mapClusterPt (l := l) (f := g)
      (s' := {y | MapClusterPt y l g}) (Eventually.of_forall hgK) (fun y _ hy => hy)
    refine h1.eventually ((hU.union hV).mem_nhdsSet.2 fun y hy => ?_)
    rcases hs hy with h | h
    · exact Or.inl (hUt ⟨hy, h⟩)
    · exact Or.inr (hVt ⟨hy, h⟩)
  obtain ⟨S, hS, hSs, hSc⟩ := hl _ hev
  have himg : IsPreconnected (g '' S) := hSc.image g hg.continuousOn
  have hfU := (ha.frequently (hU.mem_nhds (hUt ⟨ha, hat⟩))).and_eventually hS
  have hfV := (hb.frequently (hV.mem_nhds (hVt ⟨hb, hbt⟩))).and_eventually hS
  obtain ⟨s₁, h₁, h₁'⟩ := hfU.exists
  obtain ⟨s₂, h₂, h₂'⟩ := hfV.exists
  obtain ⟨z, -, hz⟩ := himg U V hU hV (by rintro _ ⟨s, hs, rfl⟩; exact hSs hs)
    ⟨_, ⟨s₁, h₁', rfl⟩, h₁⟩ ⟨_, ⟨s₂, h₂', rfl⟩, h₂⟩
  exact Set.disjoint_left.1 hUV hz.1 hz.2

private lemma ncl_atTop_conn : ∀ s ∈ (atTop : Filter ℝ), ∃ t ∈ (atTop : Filter ℝ), t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  exact ⟨Ici a, Ici_mem_atTop a, ha, isPreconnected_Ici⟩

private lemma ncl_atBot_conn : ∀ s ∈ (atBot : Filter ℝ), ∃ t ∈ (atBot : Filter ℝ), t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
  exact ⟨Iic a, Iic_mem_atBot a, ha, isPreconnected_Iic⟩

/-- coordinates on the plane -/
private noncomputable def nclι : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFunL

private lemma nclι_zero (z : ℂ) : nclι z 0 = z.re := by simp [nclι]
private lemma nclι_one (z : ℂ) : nclι z 1 = z.im := by simp [nclι]

/-- the field in coordinates -/
private noncomputable def nclf (X : ℂ → ℂ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun v => nclι (X (nclι.symm v))

private lemma ncl_deriv (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (s : ℝ) :
    HasDerivAt (fun s => nclι (Φ s x)) (nclf X (nclι (Φ s x))) s := by
  have h := nclι.hasFDerivAt.comp_hasDerivAt s (hΦd s x)
  have e : nclf X (nclι (Φ s x)) = nclι (X (Φ s x)) := by simp [nclf]
  rw [e]; exact h

private lemma ncl_flow (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (t : ℝ) :
    t ∈ lifetime (nclf X) univ (nclι x) ∧ flow (nclf X) univ t (nclι x) = nclι (Φ t x) := by
  have hlt : t ∈ lifetime (nclf X) univ (nclι x) :=
    ⟨univ, fun s => nclι (Φ s x), isOpen_univ, ordConnected_univ, trivial, trivial, by simp [hΦ0],
      fun s _ => ⟨trivial, ncl_deriv X Φ hΦd x s⟩⟩
  refine ⟨hlt, ?_⟩
  obtain ⟨C, hC⟩ := hX.lipschitzWith_of_hasCompactSupport hXK one_ne_zero
  rw [flow, dif_pos hlt]
  obtain ⟨hJ, hJc, h0, ht, hφ0, hφ⟩ := Classical.choose_spec (Classical.choose_spec hlt)
  set J := Classical.choose hlt with hJdef
  set φ := Classical.choose (Classical.choose_spec hlt) with hφdef
  set ψ : ℝ → ℂ := fun s => nclι.symm (φ s) with hψ
  have hψd : ∀ s ∈ J, HasDerivAt ψ (X (ψ s)) s := by
    intro s hs
    have h := nclι.symm.hasFDerivAt.comp_hasDerivAt s (hφ s hs).2
    have e : nclι.symm (nclf X (φ s)) = X (ψ s) := by simp [nclf, hψ]
    rw [← e]; exact h
  have hmin : min 0 t ∈ J := by rcases min_choice 0 t with h | h <;> rw [h] <;> assumption
  have hmax : max 0 t ∈ J := by rcases max_choice 0 t with h | h <;> rw [h] <;> assumption
  obtain ⟨ε, hε, hb1⟩ := Metric.isOpen_iff.1 hJ _ hmin
  obtain ⟨ε', hε', hb2⟩ := Metric.isOpen_iff.1 hJ _ hmax
  have h1 : min 0 t - ε / 2 ∈ J := hb1 (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have h2 : max 0 t + ε' / 2 ∈ J := hb2 (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hsub : Icc (min 0 t - ε / 2) (max 0 t + ε' / 2) ⊆ J := hJc.out h1 h2
  have h3 := ODE_solution_unique_of_mem_Icc (v := fun _ => X) (K := C) (s := fun _ => univ)
    (f := ψ) (g := fun s => Φ s x) (t₀ := 0) (a := min 0 t - ε / 2) (b := max 0 t + ε' / 2)
    (fun _ _ => hC.lipschitzOnWith)
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
    (fun s hs => (hψd s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => hψd s (hsub (Ioo_subset_Icc_self hs))) (fun _ _ => trivial)
    (fun s _ => (hΦd s x).continuousAt.continuousWithinAt)
    (fun s _ => hΦd s x) (fun _ _ => trivial)
    (by simp only [hψ]; rw [hφ0, hΦ0]; simp)
    (show t ∈ _ from ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩)
  have h4 : nclι (ψ t) = nclι (Φ t x) := congrArg _ h3
  simpa [hψ] using h4

private lemma ncl_omega (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (σ : Bool) :
    omegaLimitSet (nclf X) univ σ (nclι x) =
      nclι '' {y | MapClusterPt y (if σ then atTop else atBot) (fun t => Φ t x)} := by
  ext v
  constructor
  · rintro ⟨-, u, -, hu, hv⟩
    refine ⟨nclι.symm v, ?_, by simp⟩
    have h1 : Tendsto (fun k => Φ (u k) x) atTop (𝓝 (nclι.symm v)) := by
      have := (nclι.symm.continuous.tendsto v).comp hv
      refine this.congr fun k => ?_
      simp [(ncl_flow X hX hXK Φ hΦ0 hΦd x (u k)).2]
    exact MapClusterPt.of_comp hu h1.mapClusterPt
  · rintro ⟨y, hy, rfl⟩
    have : IsCountablyGenerated (if σ then (atTop : Filter ℝ) else atBot) := by
      split <;> infer_instance
    obtain ⟨u, hy', hu⟩ := MapClusterPt.exists_seq_tendsto hy
    refine ⟨trivial, u, fun k => (ncl_flow X hX hXK Φ hΦ0 hΦd x (u k)).1, hu, ?_⟩
    refine ((nclι.continuous.tendsto y).comp hy').congr fun k => ?_
    exact (ncl_flow X hX hXK Φ hΦ0 hΦd x (u k)).2.symm

/-- the limit set at one end is the zero or the closed leaf -/
private lemma ncl_limit_cases (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ : Continuous fun p : ℝ × ℂ => Φ p.1 p.2)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (K : Set ℂ) (hK : IsCompact K) (hKi : ∀ t, ∀ x ∈ K, Φ t x ∈ K) (z₀ : ℂ)
    (hz₀ : ∀ x ∈ K, X x = 0 → x = z₀)
    (hsrc : ∀ x ≠ z₀, ¬ Tendsto (fun t => Φ t x) atTop (𝓝 z₀)) (y₀ : ℂ)
    (honly : ∀ y ∈ K, ∀ T > 0, Φ T y = y → X y ≠ 0 → y ∈ range fun t => Φ t y₀)
    (x : ℂ) (hx : x ∈ K) (σ : Bool) :
    Tendsto (fun t => Φ t x) (if σ then atTop else atBot) (𝓝 z₀) ∨
      MapClusterPt y₀ (if σ then atTop else atBot) (fun t => Φ t x) := by
  set l : Filter ℝ := if σ then atTop else atBot with hl
  haveI : NeBot l := by rw [hl]; split <;> infer_instance
  have hlc : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t := by
    rw [hl]; split
    · exact ncl_atTop_conn
    · exact ncl_atBot_conn
  have hgc : ∀ x, Continuous fun t => Φ t x := fun x => hΦ.comp (continuous_id.prodMk continuous_const)
  have hmem : ∀ t, Φ t x ∈ K := fun t => hKi t x hx
  set S := {y | MapClusterPt y l (fun t => Φ t x)} with hS
  have hSK : S ⊆ K := fun y hy => hK.isClosed.mem_of_mapClusterPt hy (Eventually.of_forall hmem)
  have hSne : S.Nonempty := by
    obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt (f := l) (u := fun t => Φ t x)
      (by rw [le_principal_iff, mem_map]; exact univ_mem' hmem)
    exact ⟨y, hy⟩
  have hSc : IsCompact S := hK.of_isClosed_subset isClosed_setOf_clusterPt hSK
  have hconv : S ⊆ {z₀} → Tendsto (fun t => Φ t x) l (𝓝 z₀) := fun h =>
    hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) fun y _ hy => h hy
  have hom := ncl_omega X hX hXK Φ hΦ0 hΦd x σ
  have hpt := generalized_poincare_bendixson (M := univ) isOpen_univ (f := nclf X)
    ((nclι.contDiff.comp (hX.comp nclι.symm.contDiff)).contDiffOn) σ (x := nclι x) trivial
    (by rw [hom]; exact hSne.image _) (by rw [hom]; exact hSc.image nclι.continuous)
    (by rw [hom]; exact (ncl_cluster_conn hlc _ (hgc x) K hK hmem).image _ nclι.continuous.continuousOn)
    (by
      refine (finite_singleton (nclι z₀)).subset ?_
      rintro v ⟨hv, hv0⟩
      rw [hom] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      have : X y = 0 := by simpa [nclf] using hv0
      rw [hz₀ y (hSK hy) this]; rfl)
  rw [hom] at hpt
  rcases hpt with ⟨v, hv0, hv⟩ | ⟨v, ⟨T, hT, -, hTv⟩, hv0, hv⟩ | h
  · left
    apply hconv
    intro y hy
    have h1 : nclι y = v := by
      have : nclι y ∈ nclι '' S := ⟨y, hy, rfl⟩
      rw [hv] at this; exact this
    have h2 : X y = 0 := by rw [← h1] at hv0; simpa [nclf] using hv0
    exact hz₀ y (hSK hy) h2
  · right
    obtain ⟨y, rfl⟩ := nclι.surjective v
    rw [(ncl_flow X hX hXK Φ hΦ0 hΦd y T).2] at hTv
    have horb : ∀ t, Φ t y ∈ S := by
      intro t
      have h1 : nclι (Φ t y) ∈ orbit (nclf X) univ (nclι y) :=
        ⟨t, (ncl_flow X hX hXK Φ hΦ0 hΦd y t).1, (ncl_flow X hX hXK Φ hΦ0 hΦd y t).2⟩
      rw [← hv] at h1
      obtain ⟨w, hw, hwe⟩ := h1
      rwa [← nclι.injective hwe]
    have hyS : y ∈ S := by have := horb 0; rwa [hΦ0] at this
    obtain ⟨t, ht⟩ := honly y (hSK hyS) T hT (nclι.injective hTv)
      (fun h => hv0 (by simp [nclf, h]))
    have := horb (-t)
    rw [← ht] at this
    obtain ⟨C, hC⟩ := hX.lipschitzWith_of_hasCompactSupport hXK one_ne_zero
    have hback : Φ (-t) (Φ t y₀) = y₀ := by
      have h1 : (fun s => Φ (s - t) (Φ t y₀)) = fun s => Φ s y₀ := by
        refine ODE_solution_unique_univ (v := fun _ => X) (K := C) (s := fun _ => univ) (t₀ := t)
          (fun _ => hC.lipschitzOnWith) (fun s => ⟨?_, trivial⟩) (fun s => ⟨hΦd s _, trivial⟩)
          (by simp [hΦ0])
        exact (hΦd (s - t) (Φ t y₀)).comp_sub_const s t
      have := congrFun h1 0
      simpa [hΦ0] using this
    simp only [hback] at this
    exact this
  · left
    apply hconv
    intro y hy
    by_contra hyz
    have hy0 : X y ≠ 0 := fun h => hyz (hz₀ y (hSK hy) h)
    rcases h (nclι y) ⟨y, hy, rfl⟩ with h | ⟨-, -, a, ha, -, -, ha0, -, haω, -⟩
    · exact hy0 (by simpa [nclf] using h)
    · obtain ⟨a, haS, rfl⟩ := ha
      have ha' : a = z₀ := hz₀ a (hSK haS) (by simpa [nclf] using ha0)
      rw [ncl_omega X hX hXK Φ hΦ0 hΦd y true] at haω
      refine hsrc y hyz ?_
      refine hK.tendsto_nhds_of_unique_mapClusterPt
        (Eventually.of_forall fun t => hKi t y (hSK hy)) fun w _ hw => ?_
      have : nclι w ∈ ({nclι a} : Set _) := by rw [← haω]; exact ⟨w, by simpa using hw, rfl⟩
      rw [← ha']; exact nclι.injective this

/-- Inside a closed leaf, every leaf comes from the source. -/
private theorem ncl_tendsto_atBot (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (K : Set ℂ) (hK : IsCompact K) (hKi : ∀ t, ∀ x ∈ K, Φ t x ∈ K) (z₀ : ℂ)
    (hz₀ : ∀ x ∈ K, X x = 0 → x = z₀)
    (hsrc : ∀ x ≠ z₀, ¬ Tendsto (fun t => Φ t x) atTop (𝓝 z₀)) (y₀ : ℂ) (hy₀ : X y₀ ≠ 0)
    (honly : ∀ y ∈ K, ∀ T > 0, Φ T y = y → X y ≠ 0 → y ∈ range fun t => Φ t y₀)
    (x : ℂ) (hx : x ∈ K) (hxz : x ≠ z₀) (hxy : x ∉ range fun t => Φ t y₀) :
    Tendsto (fun t => Φ t x) atBot (𝓝 z₀) := by
  have hcase := ncl_limit_cases X hX hXK Φ hΦ.continuous hΦ0 hΦd K hK hKi z₀ hz₀ hsrc y₀ honly x hx
  rcases hcase false with h | hB
  · simpa using h
  rcases hcase true with h | hT
  · exact absurd (by simpa using h) (hsrc x hxz)
  exfalso
  simp only [if_true, Bool.false_eq_true, if_false] at hB hT
  obtain ⟨h, -, hh, h0, -, -⟩ := ncl_flowBox X Φ hΦ hΦ0 hΦd y₀ hy₀
  set W := Complex.I * X y₀ with hW
  have hW0 : W ≠ 0 := mul_ne_zero Complex.I_ne_zero hy₀
  have hh0 : h 0 = y₀ := by rw [hh]; simp [hΦ0]
  -- hits of the transversal
  have hit : ∀ l : Filter ℝ, MapClusterPt y₀ l (fun t => Φ t x) → ∀ p : ℝ → Prop, (∀ᶠ t in l, p t) →
      ∀ η > 0, ∃ t, p t ∧ ∃ q : ℝ, |q| < 1 ∧ ∃ r : ℝ, |r| < η ∧ Φ (t - q) x = y₀ + r • W := by
    intro l hl p hp η hη
    have hU : (ball (0 : ℝ) 1 ×ˢ ball (0 : ℝ) η) ∈ 𝓝 (0 : ℝ × ℝ) :=
      prod_mem_nhds (ball_mem_nhds _ one_pos) (ball_mem_nhds _ hη)
    have himg := h.image_mem_nhds h0 hU
    rw [hh0] at himg
    obtain ⟨t, ⟨q, hq, hqt⟩, hpt⟩ := ((hl.frequently himg).and_eventually hp).exists
    refine ⟨t, hpt, q.1, by simpa using hq.1, q.2, by simpa using hq.2, ?_⟩
    rw [hh] at hqt
    have := congrArg (Φ (-q.1)) hqt
    rw [hΦa, hΦa, neg_add_cancel, hΦ0] at this
    rw [this]; congr 1; ring
  have hr0 : ∀ t r : ℝ, Φ t x = y₀ + r • W → r ≠ 0 := by
    rintro t r ht rfl
    apply hxy
    refine ⟨-t, ?_⟩
    rw [zero_smul, add_zero] at ht
    simp only
    rw [← ht, hΦa, neg_add_cancel, hΦ0]
  -- the transversal arc
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ r : ℝ, |r| < δ →
      0 < (starRingEnd ℂ (X y₀) * X (y₀ + r • W)).re := by
    have hc : Continuous fun r : ℝ => (starRingEnd ℂ (X y₀) * X (y₀ + r • W)).re :=
      Complex.continuous_re.comp (continuous_const.mul (hX.continuous.comp (by fun_prop)))
    have h1 : 0 < (starRingEnd ℂ (X y₀) * X (y₀ + (0 : ℝ) • W)).re := by
      rw [zero_smul, add_zero, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.2 hy₀
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (lt_mem_nhds h1))
    exact ⟨δ, hδ, fun r hr => hb (by simpa [Real.dist_eq] using hr)⟩
  set s : ℝ → Fin 2 → ℝ := fun r => nclι (y₀ + r • W) with hs
  set π₀ : ℂ → ℝ := fun z => (starRingEnd ℂ W * (z - y₀)).re / Complex.normSq W with hπ
  have hπs : ∀ r : ℝ, π₀ (y₀ + r • W) = r := by
    intro r
    have h1 : starRingEnd ℂ W * (y₀ + r • W - y₀) = ((r * Complex.normSq W : ℝ) : ℂ) := by
      rw [add_sub_cancel_left, Complex.real_smul, mul_left_comm, mul_comm (starRingEnd ℂ W),
        Complex.mul_conj]; push_cast; ring
    simp only [hπ]
    rw [h1, Complex.ofReal_re, mul_div_assoc, div_self (Complex.normSq_pos.2 hW0).ne', mul_one]
  have hπc : Continuous π₀ :=
    (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const))).div_const _
  have hsc : Continuous s := nclι.continuous.comp (by fun_prop)
  have hsd : ∀ r, HasDerivAt s (nclι W) r := by
    intro r
    have a : HasDerivAt (fun r : ℝ => y₀ + r • W) ((1 : ℝ) • W) r :=
      ((hasDerivAt_id r).smul_const W).const_add y₀
    rw [one_smul] at a
    exact nclι.hasFDerivAt.comp_hasDerivAt r a
  have harc : IsTransversalArc (nclf X) univ (Ioo (-δ) δ) s := by
    refine ⟨isOpen_Ioo, ordConnected_Ioo, ⟨0, by simp [hδ]⟩, ?_, ?_, fun _ _ => trivial, ?_⟩
    · exact (nclι.contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
    · have hli : Function.LeftInverse (fun v => π₀ (nclι.symm v)) s := fun r => by
        simp only [hs, ContinuousLinearEquiv.symm_apply_apply, hπs]
      exact (hli.isEmbedding (hπc.comp nclι.symm.continuous) hsc).comp .subtypeVal
    · intro r hr
      have hr' := hδt r (abs_lt.2 hr)
      rw [(hsd r).deriv]
      refine ⟨fun h => hW0 (by simpa using h), ?_⟩
      simp only [nclf, hs, ContinuousLinearEquiv.symm_apply_apply, nclι_zero, nclι_one]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hr'
      simp only [hW, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      simp only [hW] at hr'
      intro h
      nlinarith
  -- four hits
  obtain ⟨t₁', -, q₁, -, r₁, hr₁, e₁⟩ := hit atTop hT (fun _ => True) (by simp) δ hδ
  have hr₁0 := abs_pos.2 (hr0 _ _ e₁)
  set t₁ := t₁' - q₁
  obtain ⟨t₂', ht₂, q₂, hq₂, r₂, hr₂, e₂⟩ := hit atTop hT (fun t => t₁ + 1 ≤ t)
    (eventually_ge_atTop _) _ hr₁0
  set t₂ := t₂' - q₂ with ht₂d
  have h12 : t₁ < t₂ := by linarith [(abs_lt.1 hq₂).2]
  obtain ⟨t₀', ht₀, q₀, hq₀, r₀, hr₀, e₀⟩ := hit atBot hB (fun t => t ≤ t₁ - 1)
    (eventually_le_atBot _) _ hr₁0
  set t₀ := t₀' - q₀ with ht₀d
  have h01 : t₀ < t₁ := by linarith [(abs_lt.1 hq₀).1]
  obtain ⟨b', hb', q, hq, r, hr, e⟩ := hit atBot hB (fun t => t ≤ t₀ - 1)
    (eventually_le_atBot _) _ hδ
  set b := b' - q with hbd
  have hb0 : b < t₀ := by linarith [(abs_lt.1 hq).1]
  have hfl : ∀ t, flow (nclf X) univ t (nclι (Φ b x)) = nclι (Φ (t + b) x) := fun t => by
    rw [(ncl_flow X hX hXK Φ hΦ0 hΦd _ t).2, hΦa]
  have hmem : ∀ t r : ℝ, |r| < δ → Φ t x = y₀ + r • W →
      nclι (Φ t x) ∈ s '' Ioo (-δ) δ := fun t r hr he => ⟨r, abs_lt.1 hr, by simp only [hs, he]⟩
  have hreg : nclf X (nclι (Φ b x)) ≠ 0 := by
    have h1 := hδt r hr
    simp only [nclf, ContinuousLinearEquiv.symm_apply_apply, e]
    intro h2
    have h3 : X (y₀ + r • W) = 0 := by simpa using h2
    rw [h3] at h1; simp at h1
  have hmono := intersections_monotone (M := univ) isOpen_univ (f := nclf X)
    ((nclι.contDiff.comp (hX.comp nclι.symm.contDiff)).contDiffOn) true
    (x₀ := nclι (Φ b x)) trivial hreg harc (hmem b r hr e) (fun t => π₀ (Φ (t + b) x))
    (by
      rintro t - - ⟨r', hr', he⟩
      rw [hfl] at he ⊢
      have he' : y₀ + r' • W = Φ (t + b) x := nclι.injective he
      rw [← he', hπs]
      exact ⟨hr', rfl⟩)
  have hin : ∀ t r : ℝ, b < t → |r| < δ → Φ t x = y₀ + r • W →
      (t - b) ∈ {t | t ∈ lifetime (nclf X) univ (nclι (Φ b x)) ∧ (if true then 0 < t else t < 0) ∧
        flow (nclf X) univ t (nclι (Φ b x)) ∈ s '' Ioo (-δ) δ} := by
    intro t r ht hr he
    refine ⟨(ncl_flow X hX hXK Φ hΦ0 hΦd _ _).1, by simpa using ht, ?_⟩
    rw [hfl, sub_add_cancel]
    exact hmem t r hr he
  have m₀ := hin t₀ r₀ hb0 (hr₀.trans hr₁) e₀
  have m₁ := hin t₁ r₁ (hb0.trans h01) hr₁ e₁
  have m₂ := hin t₂ r₂ (hb0.trans (h01.trans h12)) (hr₂.trans hr₁) e₂
  have a₀ := abs_lt.1 hr₀
  have a₂ := abs_lt.1 hr₂
  rcases hmono with hm | hm
  · have k₁ := hm m₀ m₁ (by linarith)
    have k₂ := hm m₁ m₂ (by linarith)
    simp only [sub_add_cancel, e₀, e₁, e₂, hπs] at k₁ k₂
    rcases abs_cases r₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · have k₁ := hm m₀ m₁ (by linarith)
    have k₂ := hm m₁ m₂ (by linarith)
    simp only [sub_add_cancel, e₀, e₁, e₂, hπs] at k₁ k₂
    rcases abs_cases r₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X)
    (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (K : Set ℂ) (hK : IsCompact K) (hKi : ∀ t, ∀ x ∈ K, Φ t x ∈ K) (z₀ : ℂ)
    (hz₀ : ∀ x ∈ K, X x = 0 → x = z₀) (hsrc : ∀ x ≠ z₀, ¬ Tendsto (fun t => Φ t x) atTop (𝓝 z₀))
    (y₀ : ℂ) (hy₀ : X y₀ ≠ 0)
    (honly : ∀ y ∈ K, ∀ T > 0, Φ T y = y → X y ≠ 0 → y ∈ range fun t => Φ t y₀)
    (x : ℂ) (hx : x ∈ K) (hxz : x ≠ z₀) (hxy : x ∉ range fun t => Φ t y₀) :
    Tendsto (fun t => Φ t x) atBot (𝓝 z₀) :=
  ncl_tendsto_atBot X hX hXK Φ hΦ hΦ0 hΦa hΦd K hK hKi z₀ hz₀ hsrc y₀ hy₀ honly x hx hxz hxy

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `Φ` be the flow of a compactly supported `C¹` vector field `X` on the plane and let `K` be a compact invariant set
whose only zero of `X` is `z₀`, where no orbit other than `z₀` tends to `z₀` in forward time. Suppose that every closed
orbit in `K` that is not a zero is the orbit of `y₀`. Then every point of `K` that is not `z₀` and not on the orbit of `y₀` tends to `z₀` in backward time. -/
theorem tendsto_atBot_of_periodic_boundary (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X)
    (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (K : Set ℂ) (hK : IsCompact K) (hKi : ∀ t, ∀ x ∈ K, Φ t x ∈ K) (z₀ : ℂ)
    (hz₀ : ∀ x ∈ K, X x = 0 → x = z₀) (hsrc : ∀ x ≠ z₀, ¬ Tendsto (fun t => Φ t x) atTop (𝓝 z₀))
    (y₀ : ℂ) (hy₀ : X y₀ ≠ 0)
    (honly : ∀ y ∈ K, ∀ T > 0, Φ T y = y → X y ≠ 0 → y ∈ range fun t => Φ t y₀)
    (x : ℂ) (hx : x ∈ K) (hxz : x ≠ z₀) (hxy : x ∉ range fun t => Φ t y₀) :
    Tendsto (fun t => Φ t x) atBot (𝓝 z₀) := by
  first
  | exact _root_.solution X hX hXK Φ hΦ hΦ0 hΦa hΦd K hK hKi z₀ hz₀ hsrc y₀ hy₀ honly x hx hxz hxy
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
