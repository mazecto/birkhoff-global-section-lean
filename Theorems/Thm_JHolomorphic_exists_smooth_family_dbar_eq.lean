import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Theorems.Thm_SmoothInverse_exists_openPartialHomeomorph_of_contDiffOn
import Theorems.Thm_WeakDerivative_ae_fderiv_eq_of_integral_smul_eq_neg
import Theorems.Thm_BoundedMultiplier_exists_isBoundedBilinearMap_lp
import Theorems.Thm_DbarRegularity_exists_translation_equivariant_potential
import Theorems.Thm_Nemytskii_exists_contDiff_superposition

section


namespace Fol

section
open MeasureTheory Metric Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal ContDiff

private abbrev F := EuclideanSpace ℂ (Fin 2)
private instance fact4 : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private noncomputable abbrev V := Lp F 4 (volume : Measure ℂ)

/-- `ℂ × ℂ` as a Euclidean space -/
private noncomputable def jC : (ℂ × ℂ) ≃L[ℂ] F :=
  (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm.trans (EuclideanSpace.equiv (Fin 2) ℂ).symm
private noncomputable def jj : (ℂ × ℂ) ≃L[ℝ] F :=
  { (jC.toLinearEquiv.restrictScalars ℝ) with
    continuous_toFun := jC.continuous
    continuous_invFun := jC.symm.continuous }
private lemma jj_smul (v : ℂ × ℂ) : jj (Complex.I • v) = Complex.I • jj v := map_smul jC Complex.I v

private abbrev PP := ℂ × ℂ × ℝ

private def Family (q0 : F → F →L[ℝ] F) : Prop :=
  ∃ δ > 0, ∃ G : PP → F, ContDiffOn ℝ (⊤ : ℕ∞) G (Metric.ball 0 δ) ∧
    (∀ p ∈ Metric.ball (0 : PP) δ, p.2.2 = 0 → G p = 0) ∧
    ∀ (z w : ℂ) (ε : ℝ), (z, w, ε) ∈ Metric.ball (0 : PP) δ →
      fderiv ℝ (fun z => G (z, w, ε)) z 1 + Complex.I • fderiv ℝ (fun z => G (z, w, ε)) z Complex.I
        = q0 (ε • (jj (z, w) + G (z, w, ε))) (jj (Complex.I, 0) + fderiv ℝ (fun z => G (z, w, ε)) z Complex.I)

private lemma jj_vec (z w : ℂ) : jj (z, w) = !₂[z, w] := by
  ext i; fin_cases i <;> rfl

/-! The operators supplied by the imported theorems. -/
private noncomputable def AA : V →L[ℝ] (ℂ →ᵇ F) := (DbarRegularity.exists_translation_equivariant_potential 2).choose
private def AA_spec := (DbarRegularity.exists_translation_equivariant_potential 2).choose_spec
private noncomputable def TT : V →L[ℝ] V := AA_spec.choose
private def TT_spec := AA_spec.choose_spec

private noncomputable def tr (a : ℂ) (g : V) : V :=
  Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a) g
private lemma tr_norm (a : ℂ) (g : V) : ‖tr a g‖ = ‖g‖ := Lp.norm_compMeasurePreserving g _
private lemma tr_coe (a : ℂ) (g : V) : (tr a g : ℂ → F) =ᵐ[volume] fun x => (g : ℂ → F) (x + a) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume a)
private lemma AA_tr (a : ℂ) (g : V) (x : ℂ) : AA (tr a g) x = AA g (x + a) := TT_spec.1 a g x
private lemma TT_tr (a : ℂ) (g : V) : TT (tr a g) = tr a (TT g) := TT_spec.2.1 a g
private lemma ae_shift {p : ℂ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℂ), p x) (a : ℂ) :
    ∀ᵐ x ∂(volume : Measure ℂ), p (x + a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h
private noncomputable def ev (x : ℂ) : (ℂ →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ x

private def mu_ex := BoundedMultiplier.exists_isBoundedBilinearMap_lp (X := ℂ) (F := F) (G := F) volume 4
private noncomputable def mu (b : ℂ →ᵇ (F →L[ℝ] F)) (g : V) : V := mu_ex.choose (b, g)
private lemma mu_coe (b : ℂ →ᵇ (F →L[ℝ] F)) (g : V) :
    (mu b g : ℂ → F) =ᵐ[volume] fun x => b x ((g : ℂ → F) x) := mu_ex.choose_spec.2 b g
private lemma mu_bilin : IsBoundedBilinearMap ℝ (fun p : (ℂ →ᵇ (F →L[ℝ] F)) × V => mu p.1 p.2) :=
  mu_ex.choose_spec.1

private lemma Nem_ex {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (Q : ℂ × P → W) (hQ : ContDiff ℝ ∞ Q) (hc : HasCompactSupport Q) :
    ∃ N : (ℂ →ᵇ P) → (ℂ →ᵇ W), ContDiff ℝ ∞ N ∧ ∀ u x, N u x = Q (x, u x) := by
  have key : ∀ (k : ℕ) (x : ℂ) (a : P), iteratedFDeriv ℝ k (fun p => Q (x, p)) a
      = (iteratedFDeriv ℝ k Q (x, a)).compContinuousLinearMap
          fun _ => ContinuousLinearMap.inr ℝ ℂ P := by
    intro k x a
    have h1 : (fun p => Q (x, p)) = (fun y => Q (y + (x, 0))) ∘ (ContinuousLinearMap.inr ℝ ℂ P) := by
      funext p; simp
    have h2 : ContDiff ℝ ∞ (fun y : ℂ × P => Q (y + (x, 0))) :=
      hQ.comp (contDiff_id.add contDiff_const)
    rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inr ℝ ℂ P)
      h2 a (i := k) (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_right]
    simp
  refine Nemytskii.exists_contDiff_superposition (fun x p => Q (x, p))
    (fun x => hQ.comp (contDiff_const.prodMk contDiff_id)) (fun k => ?_) (fun k R => ?_)
  · simp_rw [key]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℂ P)).continuous.comp
      (hQ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  · obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
      (hQ.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))
    refine ⟨C * ∏ _i : Fin k, ‖ContinuousLinearMap.inr ℝ ℂ P‖, fun x a _ => ?_⟩
    change ‖iteratedFDeriv ℝ k (fun p => Q (x, p)) a‖ ≤ _
    rw [key]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

private noncomputable def Nem {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (Q : ℂ × P → W) (hQ : ContDiff ℝ ∞ Q) (hc : HasCompactSupport Q) :
    (ℂ →ᵇ P) → (ℂ →ᵇ W) := (Nem_ex Q hQ hc).choose
private lemma contDiff_Nem {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (Q : ℂ × P → W) (hQ : ContDiff ℝ ∞ Q) (hc : HasCompactSupport Q) :
    ContDiff ℝ ∞ (Nem Q hQ hc) := (Nem_ex Q hQ hc).choose_spec.1
private lemma Nem_apply {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (Q : ℂ × P → W) (hQ : ContDiff ℝ ∞ Q) (hc : HasCompactSupport Q)
    (v : ℂ →ᵇ P) (x : ℂ) : Nem Q hQ hc v x = Q (x, v x) := (Nem_ex Q hQ hc).choose_spec.2 v x

private lemma du_cont {u : ℂ → F} {S : Set ℂ} (hS : IsOpen S) (hu : ContDiffOn ℝ ∞ u S) (v : ℂ) :
    ContinuousOn (fun x => fderiv ℝ u x v) S :=
  (hu.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const

private lemma phi_V_int {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (g : V) :
    Integrable (fun x => φ x • (g : ℂ → F) x) volume :=
  ((Lp.memLp g).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ.continuous hc

private lemma regular (g : V) (hg : ∀ᵐ x ∂(volume : Measure ℂ), 3 ≤ ‖x‖ → (g : ℂ → F) x = 0) {δ : ℝ} (hδ : δ ≤ 1)
    (hu : ContDiffOn ℝ ∞ (AA g) (ball 0 δ)) :
    ∀ᵐ x ∂(volume : Measure ℂ), x ∈ ball (0:ℂ) δ → fderiv ℝ (AA g) x Complex.I = (TT g : ℂ → F) x ∧
      fderiv ℝ (AA g) x 1 + Complex.I • fderiv ℝ (AA g) x Complex.I = (g : ℂ → F) x := by
  have hu1 : ContDiffOn ℝ 1 (AA g) (ball 0 δ) := hu.of_le (by simp)
  have h1 := WeakDerivative.ae_fderiv_eq_of_integral_smul_eq_neg (μ := (volume : Measure ℂ))
    isOpen_ball hu1 Complex.I (h := (TT g : ℂ → F))
    (((Lp.memLp (TT g)).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    (fun φ hφ hcφ _ => TT_spec.2.2.1 φ hφ hcφ g)
  have h2 := WeakDerivative.ae_fderiv_eq_of_integral_smul_eq_neg (μ := (volume : Measure ℂ))
    isOpen_ball hu1 1 (h := fun x => (g : ℂ → F) x - Complex.I • (TT g : ℂ → F) x)
    ((((Lp.memLp g).sub ((Lp.memLp (TT g)).const_smul Complex.I)).locallyIntegrable
      (by norm_num)).locallyIntegrableOn _)
    (fun φ hφ hcφ hs => by
      have a := TT_spec.2.2.2 φ hφ hcφ (hs.trans (ball_subset_ball hδ)) g hg
      have b : ∫ x, fderiv ℝ φ x Complex.I • AA g x = -∫ x, φ x • (TT g : ℂ → F) x :=
        TT_spec.2.2.1 φ hφ hcφ g
      have e : ∀ x, φ x • ((g : ℂ → F) x - Complex.I • (TT g : ℂ → F) x)
          = φ x • (g : ℂ → F) x - Complex.I • φ x • (TT g : ℂ → F) x := by
        intro x; rw [smul_sub, smul_comm (φ x) Complex.I]
      have i3 : Integrable (fun x => Complex.I • φ x • (TT g : ℂ → F) x) volume :=
        (phi_V_int hφ hcφ (TT g)).smul Complex.I
      simp_rw [e]
      rw [integral_sub (phi_V_int hφ hcφ g) i3, integral_smul]
      change (∫ x, fderiv ℝ φ x 1 • AA g x) = _
      change (∫ x, fderiv ℝ φ x 1 • AA g x) + Complex.I • ∫ x, fderiv ℝ φ x Complex.I • AA g x = _ at a
      rw [b, smul_neg] at a
      rw [neg_sub, sub_eq_add_neg, add_comm, ← a]; abel)
  filter_upwards [h1, h2] with x a b hx
  refine ⟨a hx, ?_⟩
  rw [a hx, b hx, sub_add_cancel]

private lemma cz0 (T : F →L[ℝ] F) : (0:ℝ) • T = 0 := ContinuousLinearMap.ext fun v => zero_smul ℝ (T v)
private lemma cz1 (c : ℝ) : c • (0 : F →L[ℝ] F) = 0 := ContinuousLinearMap.ext fun _ => smul_zero c

private noncomputable def th : ContDiffBump (0 : PP × F) := ⟨1/2, 1, by norm_num, by norm_num⟩
private noncomputable def ch : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def QQ (q0 : F → F →L[ℝ] F) (y : ℂ × (PP × F)) : F →L[ℝ] F :=
  (th y.2 * ch (y.1 + y.2.1.1)) • q0 (y.2.1.2.2 • (jj (y.1 + y.2.1.1, y.2.1.2.1) + y.2.2))

section
variable {q0 : F → F →L[ℝ] F}

private lemma QQ_smooth (hq : ContDiff ℝ ∞ q0) : ContDiff ℝ ∞ (QQ q0) := by
  have h1 : ContDiff ℝ ∞ (fun y : ℂ × (PP × F) => y.1 + y.2.1.1) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun y : ℂ × (PP × F) => jj (y.1 + y.2.1.1, y.2.1.2.1)) :=
    jj.contDiff.comp (h1.prodMk (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))))
  have h3 : ContDiff ℝ ∞ (fun y : ℂ × (PP × F) => y.2.1.2.2 • (jj (y.1 + y.2.1.1, y.2.1.2.1) + y.2.2)) :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))).smul (h2.add (contDiff_snd.comp contDiff_snd))
  exact ((th.contDiff.comp contDiff_snd).mul (ch.contDiff.comp h1)).smul (hq.comp h3)

private lemma QQ_ne {y : ℂ × (PP × F)} (h : QQ q0 y ≠ 0) : ‖y.2‖ < 1 ∧ ‖y.1 + y.2.1.1‖ < 2 := by
  constructor
  · by_contra h1
    apply h
    unfold QQ
    rw [th.zero_of_le_dist (by simpa [th] using h1), zero_mul]; exact cz0 _
  · by_contra h1
    apply h
    unfold QQ
    rw [ch.zero_of_le_dist (by simpa [ch] using h1), mul_zero]; exact cz0 _

private lemma QQ_ne3 {y : ℂ × (PP × F)} (h : QQ q0 y ≠ 0) : ‖y.1‖ < 3 := by
  obtain ⟨h1, h2⟩ := QQ_ne h
  have h3 : ‖y.2.1.1‖ ≤ ‖y.2‖ := (norm_fst_le _).trans (norm_fst_le _)
  have h4 : ‖y.1‖ ≤ ‖y.1 + y.2.1.1‖ + ‖y.2.1.1‖ := by
    simpa using norm_sub_le (y.1 + y.2.1.1) y.2.1.1
  linarith

private lemma QQ_cs : HasCompactSupport (QQ q0) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ × (PP × F)) 4) fun y hy => ?_
  by_contra h
  apply hy
  have h1 := (QQ_ne h).1
  have h2 := QQ_ne3 h
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (by linarith) (by linarith)

private lemma QQ_eps (hq0 : q0 0 = 0) {y : ℂ × (PP × F)} (h : y.2.1.2.2 = 0) : QQ q0 y = 0 := by
  unfold QQ; rw [h, zero_smul, hq0]; exact cz1 _

/-- `(g, p) ↦ (x ↦ (p, A g x))` -/
private noncomputable def LL : (V × PP) →L[ℝ] (ℂ →ᵇ (PP × F)) :=
  LinearMap.mkContinuous
    { toFun := fun q => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (q.2, AA q.1 x))
        (continuous_const.prodMk (AA q.1).continuous) (max ‖q.2‖ ‖AA q.1‖)
        (fun x => max_le_max le_rfl ((AA q.1).norm_coe_le_norm x))
      map_add' := fun q q' => by
        ext1 x
        change (q.2 + q'.2, AA (q.1 + q'.1) x) = _
        rw [map_add]; rfl
      map_smul' := fun c q => by
        ext1 x
        change (c • q.2, AA (c • q.1) x) = _
        rw [map_smul]; rfl }
    (1 + ‖AA‖) (fun q => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      change ‖(q.2, AA q.1 x)‖ ≤ _
      have h1 : ‖AA q.1 x‖ ≤ ‖AA‖ * ‖q‖ := ((AA q.1).norm_coe_le_norm x).trans
        ((AA.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _)))
      have h2 := norm_snd_le q
      have h3 := norm_nonneg q
      have h4 := norm_nonneg AA
      have h5 := mul_nonneg h4 h3
      refine max_le ?_ ?_
      · change ‖q.2‖ ≤ _; nlinarith
      · change ‖AA q.1 x‖ ≤ _; nlinarith)

private lemma LL_apply (q : V × PP) (x : ℂ) : LL q x = (q.2, AA q.1 x) := rfl

private noncomputable def c3 : V :=
  indicatorConstLp 4 (measurableSet_ball (x := (0:ℂ)) (ε := 3)) measure_ball_lt_top.ne (jj (Complex.I, 0))

private noncomputable def HH (hq : ContDiff ℝ ∞ q0) (q : V × PP) : V :=
  q.1 - mu (Nem (QQ q0) (QQ_smooth hq) QQ_cs (LL q)) (c3 + TT q.1)

private lemma HH_smooth (hq : ContDiff ℝ ∞ q0) : ContDiff ℝ ∞ (HH hq) := by
  have h1 : ContDiff ℝ ∞ (fun q : V × PP => Nem (QQ q0) (QQ_smooth hq) QQ_cs (LL q)) :=
    (contDiff_Nem (QQ q0) (QQ_smooth hq) QQ_cs).comp LL.contDiff
  have h2 : ContDiff ℝ ∞ (fun q : V × PP => c3 + TT q.1) :=
    contDiff_const.add (TT.contDiff.comp contDiff_fst)
  have h3 : ContDiff ℝ ∞ (fun p : (ℂ →ᵇ (F →L[ℝ] F)) × V => mu p.1 p.2) := mu_bilin.contDiff
  have h4 := h3.comp (h1.prodMk h2)
  exact contDiff_fst.sub h4

private lemma HH_ae (hq : ContDiff ℝ ∞ q0) (g : V) (p : PP) :
    ∀ᵐ x ∂(volume : Measure ℂ), (HH hq (g, p) : ℂ → F) x
      = (g : ℂ → F) x - QQ q0 (x, (p, AA g x)) (jj (Complex.I, 0) + (TT g : ℂ → F) x) := by
  filter_upwards [Lp.coeFn_sub g (mu (Nem (QQ q0) (QQ_smooth hq) QQ_cs (LL (g, p))) (c3 + TT g)),
    mu_coe (Nem (QQ q0) (QQ_smooth hq) QQ_cs (LL (g, p))) (c3 + TT g), Lp.coeFn_add c3 (TT g),
    indicatorConstLp_coeFn (p := 4) (hs := measurableSet_ball (x := (0:ℂ)) (ε := 3))
      (hμs := measure_ball_lt_top.ne) (c := jj (Complex.I, 0))] with x h1 h2 h3 h4
  have e : (HH hq (g, p) : ℂ → F) x = _ := h1
  rw [e, Pi.sub_apply, h2, h3, Pi.add_apply, Nem_apply, LL_apply]
  change (g : ℂ → F) x - QQ q0 (x, (p, AA g x)) (_ + _) = _
  by_cases h : QQ q0 (x, (p, AA g x)) = 0
  · rw [h]; rfl
  · have hx : x ∈ ball (0:ℂ) 3 := by simpa using QQ_ne3 h
    have h5 : (c3 : ℂ → F) x = jj (Complex.I, 0) := by
      refine h4.trans ?_
      rw [Set.indicator_of_mem hx]
    rw [h5]

private lemma HH_zero_iff (hq : ContDiff ℝ ∞ q0) (g : V) (p : PP) : HH hq (g, p) = 0 ↔
    ∀ᵐ x ∂(volume : Measure ℂ), (g : ℂ → F) x
      = QQ q0 (x, (p, AA g x)) (jj (Complex.I, 0) + (TT g : ℂ → F) x) := by
  constructor
  · intro h
    filter_upwards [HH_ae hq g p, Lp.coeFn_zero F 4 (volume : Measure ℂ)] with x h1 h2
    rw [h, h2] at h1
    exact (sub_eq_zero.1 h1.symm)
  · intro h
    refine Lp.ext ?_
    filter_upwards [HH_ae hq g p, Lp.coeFn_zero F 4 (volume : Measure ℂ), h] with x h1 h2 h3
    rw [h1, h2, ← h3, sub_self]; rfl

private lemma HH_eps (hq : ContDiff ℝ ∞ q0) (hq0 : q0 0 = 0) (g : V) (p : PP) (hp : p.2.2 = 0) :
    HH hq (g, p) = g := by
  refine Lp.ext ?_
  filter_upwards [HH_ae hq g p] with x h1
  rw [h1, QQ_eps hq0 hp]; simp

private lemma HH_deriv (hq : ContDiff ℝ ∞ q0) (hq0 : q0 0 = 0) (h : V) :
    fderiv ℝ (HH hq) 0 (h, 0) = h := by
  have h1 : HasFDerivAt (fun g : V => HH hq (g, 0))
      ((fderiv ℝ (HH hq) 0).comp (ContinuousLinearMap.inl ℝ V PP)) 0 := by
    have a : HasFDerivAt (HH hq) (fderiv ℝ (HH hq) 0) ((ContinuousLinearMap.inl ℝ V PP) 0) := by
      rw [map_zero]
      exact ((HH_smooth hq).differentiable (by simp) 0).hasFDerivAt
    exact a.comp 0 (ContinuousLinearMap.inl ℝ V PP).hasFDerivAt
  have h2 : (fun g : V => HH hq (g, 0)) = id := funext fun g => HH_eps hq hq0 g 0 rfl
  rw [h2] at h1
  exact congrArg (fun T => T h) (h1.unique (hasFDerivAt_id 0))

/-- a block triangular equivalence -/
private noncomputable def tri {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (L : X × Y →L[ℝ] X) (hL : ∀ h, L (h, 0) = h) : (X × Y) ≃L[ℝ] (X × Y) :=
  have hL2 : ∀ h k, L (h, k) = h + L (0, k) := fun h k => by
    rw [← hL h, ← map_add]; simp [hL]
  ContinuousLinearEquiv.equivOfInverse (L.prod (ContinuousLinearMap.snd ℝ X Y))
    ((ContinuousLinearMap.fst ℝ X Y - L.comp ((ContinuousLinearMap.inr ℝ X Y).comp
      (ContinuousLinearMap.snd ℝ X Y))).prod (ContinuousLinearMap.snd ℝ X Y))
    (fun ⟨h, k⟩ => by
      refine Prod.ext ?_ rfl
      change L (h, k) - L (0, k) = h
      rw [hL2]; abel)
    (fun ⟨h, k⟩ => by
      refine Prod.ext ?_ rfl
      change L (h - L (0, k), k) = h
      rw [hL2]; abel)

private lemma sol (hq : ContDiff ℝ ∞ q0) (hq0 : q0 0 = 0) : ∃ (r : ℝ) (_ : 0 < r) (T : Set PP) (_ : IsOpen T) (_ : (0:PP) ∈ T)
    (g : PP → V), ContDiffOn ℝ ∞ g T ∧ g 0 = 0 ∧ (∀ p ∈ T, HH hq (g p, p) = 0) ∧
      ∀ h : V, ∀ p : PP, ‖h‖ < r → ‖p‖ < r → HH hq (h, p) = 0 → p ∈ T ∧ h = g p := by
  let Ψ : V × PP → V × PP := fun q => (HH hq q, q.2)
  have hΨ : ContDiff ℝ ∞ Ψ := (HH_smooth hq).prodMk contDiff_snd
  have hd : HasFDerivAt Ψ (tri (fderiv ℝ (HH hq) 0) (HH_deriv hq hq0) : (V × PP) →L[ℝ] (V × PP)) 0 :=
    ((HH_smooth hq).differentiable (by simp) 0).hasFDerivAt.prodMk hasFDerivAt_snd
  obtain ⟨e, h1, h2, -, h4, -⟩ := SmoothInverse.exists_openPartialHomeomorph_of_contDiffOn isOpen_univ hΨ.contDiffOn (Set.mem_univ 0) _ hd
  have h0 : Ψ 0 = 0 := Prod.ext (HH_eps hq hq0 0 0 rfl) rfl
  have hj : ContDiff ℝ ∞ (fun p : PP => ((0:V), p)) := contDiff_const.prodMk contDiff_id
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 e.open_source 0 h2
  have key : ∀ q ∈ e.source, HH hq q = 0 → (0, q.2) ∈ e.target ∧ e.symm (0, q.2) = q := fun q hqs hz => by
    have a : e q = (0, q.2) := by rw [h1]; exact Prod.ext hz rfl
    rw [← a]; exact ⟨e.map_source hqs, e.left_inv hqs⟩
  have k0 := key 0 h2 (congrArg Prod.fst h0)
  refine ⟨r, hr, (fun p : PP => ((0:V), p)) ⁻¹' e.target, e.open_target.preimage hj.continuous, k0.1,
    fun p => (e.symm (0, p)).1, ?_, ?_, ?_, ?_⟩
  · exact contDiff_fst.comp_contDiffOn (h4.comp hj.contDiffOn fun p hp => hp)
  · exact congrArg Prod.fst k0.2
  · intro p hp
    have a : Ψ (e.symm (0, p)) = (0, p) := by rw [← h1]; exact e.right_inv hp
    have b : (e.symm (0, p)).2 = p := congrArg Prod.snd a
    have c : HH hq (e.symm (0, p)) = 0 := congrArg Prod.fst a
    have : ((e.symm (0, p)).1, p) = e.symm (0, p) := Prod.ext rfl b.symm
    rw [this, c]
  · intro h p hh hp hz
    have := key (h, p) (hrs (by rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt hh hp)) hz
    exact ⟨this.1, (congrArg Prod.fst this.2).symm⟩

private lemma th_one {y : PP × F} (h : ‖y‖ ≤ 1/2) : th y = 1 := th.one_of_mem_closedBall (by simpa [th] using h)
private lemma ch_one {y : ℂ} (h : ‖y‖ ≤ 1) : ch y = 1 := ch.one_of_mem_closedBall (by simpa [ch] using h)

private lemma HH_tr (hq : ContDiff ℝ ∞ q0) (g : V) (a w : ℂ) (ε : ℝ) (hz : HH hq (g, (0, w, ε)) = 0)
    (hp : ‖((a, w, ε) : PP)‖ ≤ 1/2) (hg : ∀ x, ‖AA g x‖ ≤ 1/2) : HH hq (tr a g, (a, w, ε)) = 0 := by
  have hp0 : ‖((0, w, ε) : PP)‖ ≤ 1/2 := by
    refine le_trans ?_ hp
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max (by simp) le_rfl
  rw [HH_zero_iff] at hz ⊢
  filter_upwards [ae_shift hz a, tr_coe a g, tr_coe a (TT g)] with x h1 h2 h3
  rw [h2, h1, TT_tr, h3, AA_tr]
  congr 1
  unfold QQ
  have t1 : th ((0, w, ε), AA g (x + a)) = 1 := th_one (by rw [Prod.norm_def]; exact max_le hp0 (hg _))
  have t2 : th ((a, w, ε), AA g (x + a)) = 1 := th_one (by rw [Prod.norm_def]; exact max_le hp (hg _))
  simp only [t1, t2, add_zero]

private lemma family (hq : ContDiff ℝ ∞ q0) (hq0 : q0 0 = 0) : Family q0 := by
  obtain ⟨r, hr, T, hT, h0T, g, hg, hg0, hgz, huq⟩ := sol hq hq0
  have hC' : 0 ≤ ‖AA‖ := norm_nonneg AA
  set C := ‖AA‖ with hCd
  have hC : 0 ≤ C := hC'
  have hcont : ContinuousAt g 0 := hg.continuousOn.continuousAt (hT.mem_nhds h0T)
  set ρ := min r (1 / (2 * (C + 1)))
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have ev1 : ∀ᶠ p in 𝓝 (0:PP), ‖g p‖ < ρ := by
    have := hcont.norm
    rw [ContinuousAt, hg0, norm_zero] at this
    exact this.eventually (gt_mem_nhds hρ)
  obtain ⟨δ0, hδ0, hb⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and (hT.mem_nhds h0T))
  set δ := min δ0 (min r (1/2))
  have hδ : 0 < δ := lt_min hδ0 (lt_min hr (by norm_num))
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hbT : ∀ p ∈ ball (0:PP) δ, p ∈ T := fun p hp => (hb p (ball_subset_ball (min_le_left _ _) hp)).2
  have hbg : ∀ p ∈ ball (0:PP) δ, ‖g p‖ < ρ := fun p hp => (hb p (ball_subset_ball (min_le_left _ _) hp)).1
  have hbA : ∀ p ∈ ball (0:PP) δ, ∀ x, ‖AA (g p) x‖ ≤ 1/2 := fun p hp x => by
    have h1 : ‖AA (g p) x‖ ≤ C * ‖g p‖ := ((AA (g p)).norm_coe_le_norm x).trans (AA.le_opNorm _)
    have h2 : ‖g p‖ ≤ 1 / (2 * (C + 1)) := (hbg p hp).le.trans (min_le_right _ _)
    have h3 : C * ‖g p‖ ≤ (C + 1) * (1 / (2 * (C + 1))) :=
      mul_le_mul (by linarith) h2 (norm_nonneg _) (by linarith)
    have h4 : (C + 1) * (1 / (2 * (C + 1))) = 1/2 := by field_simp
    linarith
  have hGs : ContDiffOn ℝ ∞ (fun p => AA (g p) 0) (ball 0 δ) :=
    ((ev 0).comp AA).contDiff.comp_contDiffOn (hg.mono hbT)
  have htr : ∀ z w ε, ((z, w, ε) : PP) ∈ ball (0:PP) δ → AA (g (z, w, ε)) 0 = AA (g (0, w, ε)) z := by
    intro z w ε hp
    have hp0 : ((0, w, ε) : PP) ∈ ball (0:PP) δ := by
      rw [mem_ball_zero_iff] at hp ⊢
      refine lt_of_le_of_lt ?_ hp
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le_max (by simp) le_rfl
    have hp' := mem_ball_zero_iff.1 hp
    have hz := HH_tr hq (g (0, w, ε)) z w ε (hgz _ (hbT _ hp0)) (hp'.le.trans hδ2) (hbA _ hp0)
    have := (huq _ (z, w, ε) (by rw [tr_norm]; exact (hbg _ hp0).trans_le (min_le_left _ _)) (hp'.trans_le hδr) hz).2
    rw [← this, AA_tr, zero_add]
  refine ⟨δ, hδ, fun p => AA (g p) 0, hGs, ?_, ?_⟩
  · intro p hp hε
    have h1 := HH_eps hq hq0 0 p hε
    have := (huq 0 p (by rwa [norm_zero]) ((mem_ball_zero_iff.1 hp).trans_le hδr) h1).2
    have h2 : AA (0 : V) = 0 := AA.map_zero
    change AA (g p) 0 = 0
    rw [← this, h2]; rfl
  · intro z w ε hp
    have hpn := mem_ball_zero_iff.1 hp
    have hz : z ∈ ball (0:ℂ) δ := mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_fst_le ((z, w, ε) : PP)) hpn)
    have hwe : ‖(w, ε)‖ < δ := lt_of_le_of_lt (norm_snd_le ((z, w, ε) : PP)) hpn
    have hmem : ∀ x ∈ ball (0:ℂ) δ, ((x, w, ε) : PP) ∈ ball (0:PP) δ := fun x hx => by
      rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt (mem_ball_zero_iff.1 hx) hwe
    have hp0 := hmem 0 (mem_ball_self hδ)
    set g0 := g (0, w, ε)
    have hu : ContDiffOn ℝ ∞ (AA g0) (ball 0 δ) := by
      have a : ContDiffOn ℝ ∞ (fun x : ℂ => AA (g (x, w, ε)) 0) (ball 0 δ) :=
        hGs.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmem
      exact a.congr fun x hx => (htr x w ε (hmem x hx)).symm
    have heq := (HH_zero_iff hq g0 (0, w, ε)).1 (hgz _ (hbT _ hp0))
    have hg3 : ∀ᵐ x ∂(volume : Measure ℂ), 3 ≤ ‖x‖ → (g0 : ℂ → F) x = 0 := by
      filter_upwards [heq] with x hx h3
      rw [hx]
      by_cases h : QQ q0 (x, ((0, w, ε), AA g0 x)) = 0
      · rw [h]; rfl
      · exact absurd (QQ_ne3 h) (not_lt.2 h3)
    have hreg := regular g0 hg3 (hδ2.trans (by norm_num)) hu
    have hae : (fun x => fderiv ℝ (AA g0) x 1 + Complex.I • fderiv ℝ (AA g0) x Complex.I)
        =ᵐ[volume.restrict (ball (0:ℂ) δ)]
        fun x => q0 (ε • (jj (x, w) + AA g0 x)) (jj (Complex.I, 0) + fderiv ℝ (AA g0) x Complex.I) := by
      refine (ae_restrict_iff' measurableSet_ball).2 ?_
      filter_upwards [hreg, heq] with x h1 h2 hx
      obtain ⟨a, b⟩ := h1 hx
      rw [b, a, h2]
      congr 1
      unfold QQ
      have hx1 : ‖x‖ < δ := mem_ball_zero_iff.1 hx
      have t1 : th ((0, w, ε), AA g0 x) = 1 := th_one (by
        rw [Prod.norm_def]
        exact max_le ((mem_ball_zero_iff.1 hp0).le.trans hδ2) (hbA _ hp0 x))
      have t2 : ch x = 1 := ch_one (by linarith)
      simp only [t1, t2, one_mul, add_zero]
      exact ContinuousLinearMap.ext fun v => one_smul ℝ _
    have hD := fun v => du_cont isOpen_ball hu v
    have hc1 : Continuous fun x : ℂ => ε • (jj (x, w) + AA g0 x) :=
      ((jj.continuous.comp (continuous_id.prodMk continuous_const)).add (AA g0).continuous).const_smul ε
    have hfin := Measure.eqOn_open_of_ae_eq hae isOpen_ball ((hD 1).add ((hD Complex.I).const_smul Complex.I))
      (ContinuousOn.clm_apply (hq.continuous.comp hc1).continuousOn (continuousOn_const.add (hD Complex.I))) hz
    have hfe : (fun x : ℂ => AA (g (x, w, ε)) 0) =ᶠ[𝓝 z] AA g0 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx using htr x w ε (hmem x hx)
    change fderiv ℝ (fun x : ℂ => AA (g (x, w, ε)) 0) z 1 + Complex.I • fderiv ℝ (fun x : ℂ => AA (g (x, w, ε)) 0) z Complex.I
      = q0 (ε • (jj (z, w) + AA (g (z, w, ε)) 0)) (jj (Complex.I, 0) + fderiv ℝ (fun x : ℂ => AA (g (x, w, ε)) 0) z Complex.I)
    rw [hfe.fderiv_eq, htr z w ε hp]
    exact hfin

end
end

end Fol

attribute [-instance] instCommCStarAlgebraComplex

open Metric
open scoped ContDiff

/-- **A smooth family of small solutions of a perturbed Cauchy–Riemann equation.** Let
`q : ℂ² → L_ℝ(ℂ², ℂ²)` be `C^∞` with `q 0 = 0`. Then there are `δ > 0` and a map `U : ℂ × ℂ × ℝ → ℂ²`,
jointly `C^∞` on the ball of radius `δ` about the origin, with `U (z, w, 0) = (z, w)`, such that for all
`(z, w, ε)` in this ball the map `u = U (·, w, ε)` satisfies
`∂ₛ u + i ∂ₜ u = q (ε u) (∂ₜ u)` at `z = s + i t`. -/
private theorem solution
    (q : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))
    (hq : ContDiff ℝ ∞ q) (hq0 : q 0 = 0) :
    ∃ δ > 0, ∃ U : ℂ × ℂ × ℝ → EuclideanSpace ℂ (Fin 2), ContDiffOn ℝ ∞ U (ball 0 δ) ∧
      (∀ z w : ℂ, (z, w, (0 : ℝ)) ∈ ball (0 : ℂ × ℂ × ℝ) δ → U (z, w, 0) = !₂[z, w]) ∧
      ∀ (z w : ℂ) (ε : ℝ), (z, w, ε) ∈ ball (0 : ℂ × ℂ × ℝ) δ →
        fderiv ℝ (fun x => U (x, w, ε)) z 1
            + Complex.I • fderiv ℝ (fun x => U (x, w, ε)) z Complex.I
          = q (ε • U (z, w, ε)) (fderiv ℝ (fun x => U (x, w, ε)) z Complex.I) := by
  obtain ⟨δ, hδ, G, hG, hGz, hGe⟩ := Fol.family hq hq0
  let pr : ℂ × ℂ × ℝ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℝ)))
  refine ⟨δ, hδ, fun p => Fol.jj (pr p) + G p,
    ((Fol.jj.contDiff.comp pr.contDiff).contDiffOn).add hG, ?_, ?_⟩
  · intro z w hp
    change Fol.jj (z, w) + G (z, w, 0) = _
    rw [hGz _ hp rfl, add_zero, Fol.jj_vec]
  · intro z w ε hp
    have hd : DifferentiableAt ℝ (fun x : ℂ => G (x, w, ε)) z := by
      have h1 : DifferentiableAt ℝ G (z, w, ε) :=
        (hG.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (fun x : ℂ => ((x, w, ε) : ℂ × ℂ × ℝ)) z :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      exact DifferentiableAt.comp z h1 h2
    have hj : HasFDerivAt (fun x : ℂ => Fol.jj (x, w))
        ((Fol.jj : (ℂ × ℂ) →L[ℝ] Fol.F).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z :=
      Fol.jj.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z w)
    have hf : fderiv ℝ (fun x : ℂ => Fol.jj (pr (x, w, ε)) + G (x, w, ε)) z
        = (Fol.jj : (ℂ × ℂ) →L[ℝ] Fol.F).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)
          + fderiv ℝ (fun x : ℂ => G (x, w, ε)) z := (hj.add hd.hasFDerivAt).fderiv
    have hv : ∀ ζ : ℂ, fderiv ℝ (fun x : ℂ => Fol.jj (pr (x, w, ε)) + G (x, w, ε)) z ζ
        = Fol.jj (ζ, 0) + fderiv ℝ (fun x : ℂ => G (x, w, ε)) z ζ := fun ζ => by rw [hf]; rfl
    have h4 : Fol.jj (1, 0) + Complex.I • Fol.jj (Complex.I, 0) = 0 := by
      rw [← Fol.jj_smul, ← map_add]
      have : ((1:ℂ), (0:ℂ)) + Complex.I • (Complex.I, (0:ℂ)) = 0 := by simp
      rw [this, map_zero]
    change fderiv ℝ (fun x : ℂ => Fol.jj (pr (x, w, ε)) + G (x, w, ε)) z 1
      + Complex.I • fderiv ℝ (fun x : ℂ => Fol.jj (pr (x, w, ε)) + G (x, w, ε)) z Complex.I
      = q (ε • (Fol.jj (z, w) + G (z, w, ε)))
        (fderiv ℝ (fun x : ℂ => Fol.jj (pr (x, w, ε)) + G (x, w, ε)) z Complex.I)
    rw [hv, hv, ← hGe z w ε hp, smul_add]
    rw [← sub_eq_zero, ← h4]; abel

end

namespace JHolomorphic

open Metric
open scoped ContDiff

/-- **A smooth family of small solutions of a perturbed Cauchy–Riemann equation.** Let
`q : ℂ² → L_ℝ(ℂ², ℂ²)` be `C^∞` with `q 0 = 0`. Then there are `δ > 0` and a map `U : ℂ × ℂ × ℝ → ℂ²`,
jointly `C^∞` on the ball of radius `δ` about the origin, with `U (z, w, 0) = (z, w)`, such that for all
`(z, w, ε)` in this ball the map `u = U (·, w, ε)` satisfies
`∂ₛ u + i ∂ₜ u = q (ε u) (∂ₜ u)` at `z = s + i t`. -/
theorem exists_smooth_family_dbar_eq
    (q : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))
    (hq : ContDiff ℝ ∞ q) (hq0 : q 0 = 0) :
    ∃ δ > 0, ∃ U : ℂ × ℂ × ℝ → EuclideanSpace ℂ (Fin 2), ContDiffOn ℝ ∞ U (ball 0 δ) ∧
      (∀ z w : ℂ, (z, w, (0 : ℝ)) ∈ ball (0 : ℂ × ℂ × ℝ) δ → U (z, w, 0) = !₂[z, w]) ∧
      ∀ (z w : ℂ) (ε : ℝ), (z, w, ε) ∈ ball (0 : ℂ × ℂ × ℝ) δ →
        fderiv ℝ (fun x => U (x, w, ε)) z 1
            + Complex.I • fderiv ℝ (fun x => U (x, w, ε)) z Complex.I
          = q (ε • U (z, w, ε)) (fderiv ℝ (fun x => U (x, w, ε)) z Complex.I) := by
  first
  | exact _root_.solution q hq hq0
  | (apply _root_.solution <;> assumption)

end JHolomorphic
