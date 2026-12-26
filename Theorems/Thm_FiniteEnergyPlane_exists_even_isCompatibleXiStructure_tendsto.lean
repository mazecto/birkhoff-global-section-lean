import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic
import Theorems.Thm_JHolomorphic_tendstoCInftyLocOn_prodMk_fderiv
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_FiniteEnergyPlane_exists_isCompatibleXiStructure_xiCoordC_eq
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.Thm_StarShapedLevel_eventually_uniform_bounds

section


set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- A smooth function equal to `1/s` for `s ≥ c`. -/
private lemma aobj_inv (c : ℝ) (hc : 0 < c) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ s, c ≤ s → g s = s⁻¹ := by
  refine ⟨fun s => Real.smoothTransition (2 * s / c - 1) * s⁻¹, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s < c / 2
    · have : (fun s => Real.smoothTransition (2 * s / c - 1) * s⁻¹) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hs] with t ht
        rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
        have ht' : t < c / 2 := ht
        rw [sub_nonpos, div_le_one hc]; linarith
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have hs0 : s ≠ 0 := by intro h; subst h; exact hs (by positivity)
      refine ContDiffAt.mul ?_ (contDiffAt_inv ℝ hs0)
      exact (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const c).sub contDiff_const)).contDiffAt
  · intro s hs
    show Real.smoothTransition (2 * s / c - 1) * s⁻¹ = s⁻¹
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [le_sub_iff_add_le, le_div_iff₀ hc]; linarith

private lemma aobj_om (u v : V 1) :
    omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  simp [omega0, dot, j0, Fin.sum_univ_four]; ring

/-- `v ↦ ω₀(a, v)`. -/
private noncomputable def aobj_omL (a : V 1) : V 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => omega0 a v
      map_add' := fun u v => by simp only [aobj_om, Pi.add_apply]; ring
      map_smul' := fun c v => by
        simp only [aobj_om, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

@[simp] private lemma aobj_omL_apply (a v : V 1) : aobj_omL a v = omega0 a v := rfl

private def aobj_q1 (x : V 1) : V 1 := HryniewiczCriterion.quatQ1 x
private def aobj_q2 (x : V 1) : V 1 := HryniewiczCriterion.quatQ2 x

private lemma aobj_cd_q1 : ContDiff ℝ ∞ aobj_q1 := by
  refine contDiff_pi.2 fun i => ?_
  have h := fun j : Fin 4 => contDiff_apply ℝ ℝ (n := ∞) (j : Fin (2 * (1 + 1)))
  fin_cases i <;> simp [aobj_q1, HryniewiczCriterion.quatQ1] <;>
    first | exact h _ | exact (h _).neg

private lemma aobj_cd_q2 : ContDiff ℝ ∞ aobj_q2 := by
  refine contDiff_pi.2 fun i => ?_
  have h := fun j : Fin 4 => contDiff_apply ℝ ℝ (n := ∞) (j : Fin (2 * (1 + 1)))
  fin_cases i <;> simp [aobj_q2, HryniewiczCriterion.quatQ2] <;>
    first | exact h _ | exact (h _).neg

/-- The projected vector `q y - (L (q y) / L y) y`, with the cutoff inverse `g`. -/
private noncomputable def aobj_W (g : ℝ → ℝ) (q : V 1 → V 1) (p : V 1 × (V 1 →L[ℝ] ℝ)) : V 1 :=
  q p.1 - (p.2 (q p.1) * g (p.2 p.1)) • p.1

/-- The model field as a function of the first jet. -/
private noncomputable def aobj_F (g : ℝ → ℝ) (p : V 1 × (V 1 →L[ℝ] ℝ)) : V 1 →L[ℝ] V 1 :=
  g (dot p.1 p.1) • (-(aobj_omL (aobj_W g aobj_q2 p)).smulRight (aobj_W g aobj_q2 p) -
    (aobj_omL (aobj_W g aobj_q1 p)).smulRight (aobj_W g aobj_q1 p))

private lemma aobj_cd_om {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → V 1}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun y => omega0 (f y) (g y)) := by
  have hfi := fun i => contDiff_pi.1 hf i
  have hgi := fun i => contDiff_pi.1 hg i
  simp only [aobj_om]
  exact ((((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).add ((hfi 2).mul (hgi 3))).sub
    ((hfi 3).mul (hgi 2))

private lemma aobj_cd_F (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (aobj_F g) := by
  have hW : ∀ q : V 1 → V 1, ContDiff ℝ ∞ q → ContDiff ℝ ∞ (aobj_W g q) := by
    intro q hq
    have h1 : ContDiff ℝ ∞ (fun p : V 1 × (V 1 →L[ℝ] ℝ) => q p.1) := hq.comp contDiff_fst
    exact h1.sub (((contDiff_snd.clm_apply h1).mul
      (hg.comp (contDiff_snd.clm_apply contDiff_fst))).smul contDiff_fst)
  have hdot : ContDiff ℝ ∞ (fun p : V 1 × (V 1 →L[ℝ] ℝ) => dot p.1 p.1) := by
    unfold dot
    exact ContDiff.sum fun i _ =>
      ((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ i).comp contDiff_fst)
  refine contDiff_clm_apply_iff.2 fun v => ?_
  have h2 := hW _ aobj_cd_q2
  have h1 := hW _ aobj_cd_q1
  exact (hg.comp hdot).smul ((((aobj_cd_om h2 contDiff_const).smul h2).neg).sub
    ((aobj_cd_om h1 contDiff_const).smul h1))

private lemma aobj_compat (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (c : ℝ) (g : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgc : ∀ s, c ≤ s → g s = s⁻¹)
    (hb : ∀ x, H x = 1 → c ≤ dot x x ∧ c ≤ fderiv ℝ H x x) :
    IsCompatibleXiStructure H (fun y => aobj_F g (y, fderiv ℝ H y)) := by
  obtain ⟨J, hJ, hJeq⟩ := exists_isCompatibleXiStructure_xiCoordC_eq H hH (fun _ => Complex.I)
    contDiff_const (fun _ => by simp)
  have key : ∀ x ∈ energySurface H, ∀ v, IsInXi H x v →
      aobj_F g (x, fderiv ℝ H x) v = J x v := by
    intro x hx v hv
    have hx1 : H x = 1 := hx
    obtain ⟨hb1, hb2⟩ := hb x hx1
    have hJv : IsInXi H x (J x v) := (hJ.2 x hx v v hv hv).1
    have e := eq_xiCoordC_smul_xiFrame H hH hx1 hJv
    rw [hJeq x hx v hv] at e
    rw [e]
    have hdd : 0 < dot x x := by
      have hx0 : x ≠ 0 := by
        rintro rfl; have := hH.2.2 0 hx1; simp at this
      have : ∃ i, x i ≠ 0 := by
        by_contra h; push_neg at h; exact hx0 (funext h)
      obtain ⟨i, hi⟩ := this
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
    have hr : HryniewiczCriterion.euclidNorm (toR4 x) * HryniewiczCriterion.euclidNorm (toR4 x) =
        dot x x := Real.mul_self_sqrt hdd.le
    set r := HryniewiczCriterion.euclidNorm (toR4 x) with hrdef
    have hr0 : r ≠ 0 := by intro h; rw [h] at hr; linarith
    have hW2 : ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x)) =
        r⁻¹ • aobj_W g aobj_q2 (x, fderiv ℝ H x) := by
      simp only [aobj_W, hgc _ hb2, ← div_eq_mul_inv]; rfl
    have hW1 : ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x)) =
        r⁻¹ • aobj_W g aobj_q1 (x, fderiv ℝ H x) := by
      simp only [aobj_W, hgc _ hb2, ← div_eq_mul_inv]; rfl
    have hco : xiCoordC H x v =
        ⟨omega0 v (ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x))),
          omega0 (ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x))) v⟩ := by
      simp only [xiCoordC, HryniewiczCriterion.xiCoords, aobj_om]; rfl
    rw [hco, hW1, hW2]
    simp only [aobj_F]
    rw [hgc _ hb1, ← hr]
    generalize aobj_W g aobj_q2 (x, fderiv ℝ H x) = A
    generalize aobj_W g aobj_q1 (x, fderiv ℝ H x) = B
    ext i
    simp [aobj_om]
    field_simp
    ring
  refine ⟨(aobj_cd_F g hg).comp (contDiff_id.prodMk (hH.1.fderiv_right (m := ∞) (by simp))), ?_⟩
  intro x hx v w hv hw
  obtain ⟨h1, h2, h3, h4⟩ := hJ.2 x hx v w hv hw
  simp only [key x hx v hv, key x hx w hw, key x hx _ h1]
  exact ⟨h1, h2, h3, h4⟩

private lemma aobj_sq_le (x : V 1) : ‖x‖ ^ 2 ≤ dot x x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (2 * (1 + 1))))
    (fun i => ‖x i‖)
  have h : ‖x‖ ≤ ‖x i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    rw [← hi]; exact Finset.le_sup' (fun i => ‖x i‖) (Finset.mem_univ j)
  calc ‖x‖ ^ 2 ≤ ‖x i‖ ^ 2 := by gcongr
    _ = x i * x i := by rw [Real.norm_eq_abs, sq_abs, sq]
    _ ≤ dot x x := Finset.single_le_sum (f := fun i => x i * x i)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Uniform bounds for one level. -/
private lemma aobj_bd (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ c, 0 < c ∧ ∀ x, H x = 1 → c ≤ dot x x ∧ c ≤ fderiv ℝ H x x := by
  obtain ⟨a, b, c, ha, hc, h⟩ := StarShapedLevel.eventually_uniform_bounds
    (hH.1.of_le (by simp)) hH.2.1 hH.2.2 (Hs := fun _ => H)
    (fun _ => hH.1.differentiable (by simp)) (fun _ => hH.2.1) (fun _ => hH.2.2)
    (fun u hu x => ⟨Set.univ, univ_mem, by
      filter_upwards with _ y _ using refl_mem_uniformity hu⟩)
    (fun u hu x => ⟨Set.univ, univ_mem, by
      filter_upwards with _ y _ using refl_mem_uniformity hu⟩)
  obtain ⟨k, hk⟩ := h.exists
  refine ⟨min (a ^ 2) c, by positivity, fun x hx => ⟨?_, (min_le_right _ _).trans (hk x hx).2.2⟩⟩
  exact (min_le_left _ _).trans
    ((pow_le_pow_left₀ ha.le (hk x hx).1 2).trans (aobj_sq_le x))

private lemma aobj_F_neg (g : ℝ → ℝ) (x : V 1) (L : V 1 →L[ℝ] ℝ) : aobj_F g (-x, -L) = aobj_F g (x, L) := by
  have q1 : aobj_q1 (-x) = -aobj_q1 x := by
    ext k; fin_cases k <;> simp [aobj_q1, HryniewiczCriterion.quatQ1]
  have q2 : aobj_q2 (-x) = -aobj_q2 x := by
    ext k; fin_cases k <;> simp [aobj_q2, HryniewiczCriterion.quatQ2]
  have w : ∀ q : V 1 → V 1, q (-x) = -q x → aobj_W g q (-x, -L) = -aobj_W g q (x, L) := by
    intro q hq
    simp only [aobj_W, hq, ContinuousLinearMap.neg_apply, map_neg, neg_neg, smul_neg]; abel
  have hd : dot (-x) (-x) = dot x x := by simp [dot]
  have o : ∀ a v : V 1, omega0 (-a) v = -omega0 a v := fun a v => by simp only [aobj_om, Pi.neg_apply]; ring
  ext v i
  simp only [aobj_F, w _ q1, w _ q2, hd]
  simp [o]

private theorem exists_even_isCompatibleXiStructure_tendsto_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    ∃ (J : V 1 → V 1 →L[ℝ] V 1) (Js : ℕ → V 1 → V 1 →L[ℝ] V 1),
      IsCompatibleXiStructure H J ∧ (∀ k, IsCompatibleXiStructure (Hs k) (Js k)) ∧
      JHolomorphic.TendstoCInftyLocOn Js J Set.univ ∧
      ((∀ x, H (-x) = H x) → ∀ x, J (-x) = J x) := by
  classical
  have h0 : TendstoLocallyUniformly Hs H atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    have h := hconv K (Set.subset_univ _) hK 0
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with k hk x hx
    have := hk x hx
    rwa [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, LinearIsometryEquiv.dist_map] at this
  have h1 : TendstoLocallyUniformly (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    have h := hconv K (Set.subset_univ _) hK 1
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with k hk x hx
    refine lt_of_le_of_lt ?_ (hk x hx)
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have := (iteratedFDeriv ℝ 1 H x - iteratedFDeriv ℝ 1 (Hs k) x).le_opNorm (fun _ => v)
    simpa [iteratedFDeriv_one_apply] using this
  obtain ⟨a, b, c, ha, hc, hev⟩ := StarShapedLevel.eventually_uniform_bounds
    (hH.1.of_le (by simp)) hH.2.1 hH.2.2 (fun k => (hHs k).1.differentiable (by simp))
    (fun k => (hHs k).2.1) (fun k => (hHs k).2.2) h0 h1
  obtain ⟨c₀, hc₀, hb₀⟩ := aobj_bd H hH
  set m := min c₀ (min (a ^ 2) c) with hm
  have hm0 : 0 < m := by positivity
  have hev' : ∀ᶠ k in atTop, ∀ x, Hs k x = 1 → m ≤ dot x x ∧ m ≤ fderiv ℝ (Hs k) x x := by
    filter_upwards [hev] with k hk x hx
    have hma : m ≤ a ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hmc : m ≤ c := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨hma.trans ((pow_le_pow_left₀ ha.le (hk x hx).1 2).trans (aobj_sq_le x)),
      hmc.trans (hk x hx).2.2⟩
  obtain ⟨g, hg, hgm⟩ := aobj_inv m hm0
  have hall : ∀ k, ∃ J, IsCompatibleXiStructure (Hs k) J ∧
      ((∀ x, Hs k x = 1 → m ≤ dot x x ∧ m ≤ fderiv ℝ (Hs k) x x) →
        J = fun y => aobj_F g (y, fderiv ℝ (Hs k) y)) := by
    intro k
    by_cases h : ∀ x, Hs k x = 1 → m ≤ dot x x ∧ m ≤ fderiv ℝ (Hs k) x x
    · exact ⟨_, aobj_compat (Hs k) (hHs k) m g hg hgm h, fun _ => rfl⟩
    · obtain ⟨c', hc', hb'⟩ := aobj_bd (Hs k) (hHs k)
      obtain ⟨g', hg', hgm'⟩ := aobj_inv c' hc'
      exact ⟨_, aobj_compat (Hs k) (hHs k) c' g' hg' hgm' hb', fun h' => absurd h' h⟩
  choose Js hJs hJeq using hall
  refine ⟨fun y => aobj_F g (y, fderiv ℝ H y), Js,
    aobj_compat H hH m g hg hgm fun x hx =>
      ⟨(min_le_left _ _).trans (hb₀ x hx).1, (min_le_left _ _).trans (hb₀ x hx).2⟩, hJs, ?_, fun he x => ?_⟩
  rotate_left
  · have h2 := (ContinuousLinearEquiv.neg ℝ (M := V 1)).comp_right_fderiv (f := H) (x := x)
    rw [show H ∘ (ContinuousLinearEquiv.neg ℝ (M := V 1)) = H from funext he] at h2
    have h3 : fderiv ℝ H (-x) = -fderiv ℝ H x := by
      rw [h2]; ext v; simp
    simp only [h3, aobj_F_neg]
  have hjet := JHolomorphic.tendstoCInftyLocOn_prodMk_fderiv isOpen_univ Hs H
    (fun k => (hHs k).1.contDiffOn) hH.1.contDiffOn hconv
  have hsm : ∀ G : V 1 → ℝ, IsStrictlyStarShapedLevel G →
      ContDiffOn ℝ ∞ (fun x => (x, fderiv ℝ G x)) Set.univ := fun G hG =>
    (contDiff_id.prodMk (hG.1.fderiv_right (m := ∞) (by simp))).contDiffOn
  have hcst : JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => aobj_F g) (aobj_F g) Set.univ := by
    intro K _ _ n
    exact fun u hu => Eventually.of_forall fun k x _ => refl_mem_uniformity hu
  have hcomp := tendstoCInftyLocOn_comp isOpen_univ isOpen_univ _ _ (fun _ => aobj_F g) (aobj_F g)
    (fun k => hsm (Hs k) (hHs k)) (hsm H hH) (fun _ => (aobj_cd_F g hg).contDiffOn)
    (aobj_cd_F g hg).contDiffOn (fun _ => Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _) hjet hcst
  intro K hKU hK n
  refine (hcomp K hKU hK n).congr ?_
  filter_upwards [hev'] with k hk x _
  rw [hJeq k hk]; rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    ∃ (J : V 1 → V 1 →L[ℝ] V 1) (Js : ℕ → V 1 → V 1 →L[ℝ] V 1),
      IsCompatibleXiStructure H J ∧ (∀ k, IsCompatibleXiStructure (Hs k) (Js k)) ∧
      JHolomorphic.TendstoCInftyLocOn Js J Set.univ ∧
      ((∀ x, H (-x) = H x) → ∀ x, J (-x) = J x) :=
  exists_even_isCompatibleXiStructure_tendsto_aux H hH Hs hHs hconv

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let strictly star-shaped Hamiltonians `Hs k` converge to `H` in `C^∞_loc`. There are compatible complex structures `J` on the contact planes of `H⁻¹(1)` and `Js k` on those of `(Hs k)⁻¹(1)` with `Js k → J` in `C^∞_loc`, and `J (-x) = J x` for all `x` if `H` is even. -/
theorem exists_even_isCompatibleXiStructure_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    ∃ (J : V 1 → V 1 →L[ℝ] V 1) (Js : ℕ → V 1 → V 1 →L[ℝ] V 1),
      IsCompatibleXiStructure H J ∧ (∀ k, IsCompatibleXiStructure (Hs k) (Js k)) ∧
      JHolomorphic.TendstoCInftyLocOn Js J Set.univ ∧
      ((∀ x, H (-x) = H x) → ∀ x, J (-x) = J x) := by
  first
  | exact _root_.solution H hH Hs hHs hconv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
