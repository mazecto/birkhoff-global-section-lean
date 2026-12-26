import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_halfCyl_exists_seq_tendsto_eigen_of_shift_close
import Theorems.Thm_FiniteEnergyPlane_halfCyl_slice_deriv_sq_le_of_logDeriv_bound
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_comp_add

section


open scoped Topology ContDiff RealInnerProductSpace
open Set Filter CauchyRiemannIndex MeasureTheory

namespace HCL

variable {n : ℕ}

private abbrev Op (n : ℕ) := Vec n →L[ℝ] Vec n

/-- matrices as operators -/
private noncomputable def TL (n : ℕ) : Mat n ≃L[ℝ] (Op n) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n ⊕ Fin n)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private lemma TL_apply (M : Mat n) (v : Vec n) : TL n M v = Matrix.toEuclideanLin M v := rfl

/-- The open half-cylinder (as a strip). -/
private def Ω : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ

private lemma isOpen_Ω : IsOpen Ω := isOpen_Ioi.prod isOpen_univ

private lemma mem_Ω {s t : ℝ} (hs : 0 < s) : (s, t) ∈ Ω := ⟨hs, trivial⟩

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `∂ₛu`. -/
private noncomputable def pS (u : ℝ × ℝ → F) (x : ℝ × ℝ) : F := fderiv ℝ u x (1, 0)
/-- `∂ₜu`. -/
private noncomputable def pT (u : ℝ × ℝ → F) (x : ℝ × ℝ) : F := fderiv ℝ u x (0, 1)

/-- Smooth on `Ω`. -/
private abbrev Sm (u : ℝ × ℝ → F) : Prop := ContDiffOn ℝ ∞ u Ω

private lemma Sm.dS {u : ℝ × ℝ → F} (hu : Sm u) : Sm (pS u) :=
  (hu.fderiv_of_isOpen isOpen_Ω (by simp)).clm_apply contDiffOn_const

private lemma Sm.dT {u : ℝ × ℝ → F} (hu : Sm u) : Sm (pT u) :=
  (hu.fderiv_of_isOpen isOpen_Ω (by simp)).clm_apply contDiffOn_const

private lemma Sm.diffAt {u : ℝ × ℝ → F} (hu : Sm u) {x : ℝ × ℝ} (hx : x ∈ Ω) :
    DifferentiableAt ℝ u x :=
  (hu.contDiffAt (isOpen_Ω.mem_nhds hx)).differentiableAt (by simp)

private lemma Sm.cont {u : ℝ × ℝ → F} (hu : Sm u) : ContinuousOn u Ω := hu.continuousOn

private lemma Sm.hasDerivAt_s {u : ℝ × ℝ → F} (hu : Sm u) {s t : ℝ} (hs : 0 < s) :
    HasDerivAt (fun σ => u (σ, t)) (pS u (s, t)) s := by
  have h := (hu.diffAt (mem_Ω (t := t) hs)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact h

private lemma Sm.hasDerivAt_t {u : ℝ × ℝ → F} (hu : Sm u) {s t : ℝ} (hs : 0 < s) :
    HasDerivAt (fun τ => u (s, τ)) (pT u (s, t)) t := by
  have h := (hu.diffAt (mem_Ω (t := t) hs)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  exact h

private lemma cont_slice {G : Type*} [TopologicalSpace G] {w : ℝ × ℝ → G} (hw : ContinuousOn w Ω)
    {s : ℝ} (hs : 0 < s) : Continuous fun t => w (s, t) :=
  hw.comp_continuous (continuous_const.prodMk continuous_id) fun _ => mem_Ω hs

end

/-- differentiation under the integral sign -/
private lemma param_deriv (F F' : ℝ × ℝ → ℝ) (hF : ContinuousOn F Ω) (hF' : ContinuousOn F' Ω)
    (hd : ∀ σ t, 0 < σ → HasDerivAt (fun σ => F (σ, t)) (F' (σ, t)) σ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun σ => ∫ t in (0:ℝ)..1, F (σ, t)) (∫ t in (0:ℝ)..1, F' (s, t)) s := by
  have hK : IsCompact (Metric.closedBall s (s / 2) ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hKΩ : Metric.closedBall s (s / 2) ×ˢ Icc (0:ℝ) 1 ⊆ Ω := by
    rintro ⟨a, b⟩ ⟨ha, -⟩
    refine ⟨?_, trivial⟩
    rw [Metric.mem_closedBall, Real.dist_eq] at ha
    show 0 < a
    have := neg_abs_le (a - s)
    linarith
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF'.mono hKΩ)
  have hball : Metric.ball s (s / 2) ⊆ Ioi 0 := by
    intro a ha
    rw [Metric.mem_ball, Real.dist_eq] at ha
    show 0 < a
    have := neg_abs_le (a - s)
    linarith
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (F := fun σ t => F (σ, t)) (F' := fun σ t => F' (σ, t)) (x₀ := s)
    (bound := fun _ => M) (Metric.ball_mem_nhds s (by linarith : 0 < s / 2))
    ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact this.2
  · filter_upwards [Ioi_mem_nhds hs] with σ hσ
    exact (cont_slice hF hσ).aestronglyMeasurable
  · exact (cont_slice hF hs).intervalIntegrable _ _
  · exact (cont_slice hF' hs).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht σ hσ => hM (σ, t) ⟨Metric.ball_subset_closedBall hσ, ?_⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · exact Eventually.of_forall fun t _ σ hσ => hd σ t (hball hσ)

/-- `∫₀¹ ⟪u(s, t), v(s, t)⟫ dt` -/
private noncomputable def Ip (u v : ℝ × ℝ → Vec n) (s : ℝ) : ℝ := ∫ t in (0:ℝ)..1, ⟪u (s, t), v (s, t)⟫

private lemma cont_inner {u v : ℝ × ℝ → Vec n} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω) {s : ℝ}
    (hs : 0 < s) : Continuous fun t => ⟪u (s, t), v (s, t)⟫ :=
  (cont_slice hu hs).inner (cont_slice hv hs)

private lemma Ip_hasDerivAt {u v : ℝ × ℝ → Vec n} (hu : Sm u) (hv : Sm v) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Ip u v) (Ip (pS u) v s + Ip u (pS v) s) s := by
  have h := param_deriv (fun x => ⟪u x, v x⟫) (fun x => ⟪pS u x, v x⟫ + ⟪u x, pS v x⟫)
    (hu.cont.inner hv.cont) ((hu.dS.cont.inner hv.cont).add (hu.cont.inner hv.dS.cont))
    (fun σ t hσ => ((hu.hasDerivAt_s hσ).inner ℝ (hv.hasDerivAt_s hσ)).congr_deriv
      (add_comm _ _)) hs
  refine h.congr_deriv ?_
  simp only [Ip]
  exact intervalIntegral.integral_add ((cont_inner hu.dS.cont hv.cont hs).intervalIntegrable _ _)
    ((cont_inner hu.cont hv.dS.cont hs).intervalIntegrable _ _)

private lemma Ip_comm (u v : ℝ × ℝ → Vec n) (s : ℝ) : Ip u v s = Ip v u s := by
  simp only [Ip, real_inner_comm]

/-- matrix fields as operator fields -/
private lemma TL_eq_sum (M : Mat n) :
    TL n M = ∑ i, ∑ j, M i j • TL n (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul]
  congr 1
  ext a b
  simp [Matrix.single_apply]

private lemma norm_TL_le (M : Mat n) :
    ‖TL n M‖ ≤ ∑ i, ∑ j, |M i j| * ‖TL n (Matrix.single i j 1)‖ := by
  rw [TL_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- entrywise smallness gives operator smallness -/
private lemma op_small : ∃ c, 0 < c ∧ ∀ (M : Mat n) (δ : ℝ), 0 ≤ δ → (∀ i j, |M i j| ≤ δ) →
    ‖TL n M‖ ≤ c * δ := by
  set c0 := ∑ i, ∑ j, ‖TL n (Matrix.single i j (1:ℝ))‖
  have hc0 : 0 ≤ c0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨1 + c0, by linarith only [hc0], fun M δ hδ hM => (norm_TL_le M).trans ?_⟩
  calc ∑ i, ∑ j, |M i j| * ‖TL n (Matrix.single i j 1)‖
      ≤ ∑ i, ∑ j, δ * ‖TL n (Matrix.single i j (1:ℝ))‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _)
    _ = δ * c0 := by simp only [c0, Finset.mul_sum]
    _ ≤ (1 + c0) * δ := by nlinarith only [hδ, hc0]

end HCL

/-! Slice quantities `F, D, G, α, q` of a smooth map on the half-cylinder and the normalized
slices `v = F^{-1/2} ζ`. -/


namespace HCL

variable {n : ℕ} (ζ : ℝ × ℝ → Vec n)

private noncomputable def Fz (s : ℝ) : ℝ := ∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2
private noncomputable def Dz (s : ℝ) : ℝ := ∫ t in (0:ℝ)..1, ⟪ζ (s, t), pS ζ (s, t)⟫
private noncomputable def Gz (s : ℝ) : ℝ := ∫ t in (0:ℝ)..1, ‖pS ζ (s, t)‖ ^ 2
private noncomputable def αz (s : ℝ) : ℝ := Dz ζ s / Fz ζ s
private noncomputable def qz (s : ℝ) : ℝ := Gz ζ s / Fz ζ s - (αz ζ s) ^ 2
/-- normalized slice -/
private noncomputable def vz (s t : ℝ) : Vec n := (Real.sqrt (Fz ζ s))⁻¹ • ζ (s, t)
/-- its `s`-derivative -/
private noncomputable def wz (s t : ℝ) : Vec n :=
  (Real.sqrt (Fz ζ s))⁻¹ • (pS ζ (s, t) - αz ζ s • ζ (s, t))

variable {ζ}

private lemma Fz_eq_Ip (s : ℝ) : Fz ζ s = Ip ζ ζ s := by
  simp only [Fz, Ip, real_inner_self_eq_norm_sq]

private lemma Gz_eq_Ip (s : ℝ) : Gz ζ s = Ip (pS ζ) (pS ζ) s := by
  simp only [Gz, Ip, real_inner_self_eq_norm_sq]

private lemma Fz_hasDerivAt (hζ : Sm ζ) {s : ℝ} (hs : 0 < s) : HasDerivAt (Fz ζ) (2 * Dz ζ s) s := by
  have h := Ip_hasDerivAt hζ hζ hs
  have e : Fz ζ = Ip ζ ζ := funext Fz_eq_Ip
  rw [e]
  refine h.congr_deriv ?_
  simp only [Dz, Ip]
  rw [show (fun t => ⟪pS ζ (s, t), ζ (s, t)⟫) = fun t => ⟪ζ (s, t), pS ζ (s, t)⟫ from
    funext fun t => real_inner_comm _ _]
  ring

end HCL

namespace UEDA

private lemma vecToC_re_conj (a b : Vec 1) :
    (starRingEnd ℂ (FiniteEnergyPlane.vecToC a) * FiniteEnergyPlane.vecToC b).re = ⟪a, b⟫ := by
  simp only [FiniteEnergyPlane.vecToC, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, RCLike.inner_apply, conj_trivial]
  ring

private lemma vecToC_cont : Continuous FiniteEnergyPlane.vecToC := by
  unfold FiniteEnergyPlane.vecToC
  have h1 : Continuous fun a : Vec 1 => a (Sum.inl 0) := by fun_prop
  have h2 : Continuous fun a : Vec 1 => a (Sum.inr 0) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

private lemma inner_pos_of_close {n : ℕ} {a b : Vec n} (h : ‖b - a‖ < ‖a‖) : 0 < ⟪a, b⟫ := by
  have e : b = a + (b - a) := by abel
  rw [e, inner_add_right, real_inner_self_eq_norm_sq]
  have h1 := neg_abs_le ⟪a, b - a⟫
  have h2 := abs_real_inner_le_norm a (b - a)
  have h3 : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg _) h
  nlinarith

/-- A periodic `C¹` loop is bounded by its `L²` norm plus that of its derivative. -/
private lemma sup_le_L2 {n : ℕ} (v v' : ℝ → Vec n) (hd : ∀ t, HasDerivAt v (v' t) t) (hc : Continuous v')
    (hp : Function.Periodic v 1) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∫ t in (0:ℝ)..1, ‖v t‖ ^ 2 ≤ A ^ 2) (h2 : ∫ t in (0:ℝ)..1, ‖v' t‖ ^ 2 ≤ B ^ 2) (t : ℝ) :
    ‖v t‖ ≤ A + B := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have cs : ∀ g : ℝ → ℝ, Continuous g → ∀ K : ℝ, 0 ≤ K → ∫ t in (0:ℝ)..1, g t ^ 2 ≤ K ^ 2 →
      ∫ t in (0:ℝ)..1, g t ≤ K := by
    intro g hg K hK h
    set I := ∫ t in (0:ℝ)..1, g t
    have h0 : 0 ≤ ∫ t in (0:ℝ)..1, (g t ^ 2 - 2 * I * g t + I ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => by nlinarith [sq_nonneg (g t - I)]
    have i1 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 := (hg.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => 2 * I * g t) volume 0 1 :=
      (continuous_const.mul hg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at h0
    have : I ^ 2 ≤ K ^ 2 := by nlinarith
    nlinarith
  have k1 := cs _ hvc.norm A hA h1
  have k2 := cs _ hc.norm B hB h2
  obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ zero_lt_one t
  rw [hyt]
  have hpt : ∀ x ∈ Icc (0:ℝ) 1, ‖v y‖ - B ≤ ‖v x‖ := by
    intro x hx
    have e : ∫ τ in x..y, v' τ = v y - v x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ) (hc.intervalIntegrable _ _)
    have h3 : ‖v y - v x‖ ≤ ∫ τ in (0:ℝ)..1, ‖v' τ‖ := by
      rw [← e]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_set (hc.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => norm_nonneg _) (HasSubset.Subset.eventuallyLE ?_)
      intro z hz
      rw [uIoc, mem_Ioc] at hz
      exact ⟨lt_of_le_of_lt (le_min hx.1 hy.1) hz.1, hz.2.trans (max_le hx.2 hy.2.le)⟩
    have := norm_sub_norm_le (v y) (v x)
    linarith
  have h4 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one intervalIntegrable_const
    (hvc.norm.intervalIntegrable 0 1) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h4
  linarith

/-- `F' ≤ -2a F` gives exponential decay. -/
private lemma decay_of_deriv (F D : ℝ → ℝ) (a s₀ : ℝ) (hd : ∀ s ≥ s₀, HasDerivAt F (2 * D s) s)
    (h : ∀ s ≥ s₀, D s ≤ -a * F s) (s : ℝ) (hs : s₀ ≤ s) :
    F s ≤ F s₀ * Real.exp (2 * a * s₀) * Real.exp (-(2 * a * s)) := by
  have hg : ∀ s ≥ s₀, HasDerivAt (fun s => F s * Real.exp (2 * a * s))
      (2 * D s * Real.exp (2 * a * s) + F s * (Real.exp (2 * a * s) * (2 * a))) s := fun s hs =>
    (hd s hs).mul ((by simpa using (hasDerivAt_id s).const_mul (2 * a) :
      HasDerivAt (fun s => 2 * a * s) (2 * a) s).exp)
  have hanti : AntitoneOn (fun s => F s * Real.exp (2 * a * s)) (Ici s₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [(hg x (interior_subset hx)).deriv]
    have := h x (interior_subset hx)
    nlinarith [Real.exp_pos (2 * a * x)]
  have h1 := hanti (mem_Ici.2 le_rfl) hs hs
  simp only at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(2 * a * s))).le
  rw [mul_assoc, ← Real.exp_add, show 2 * a * s + -(2 * a * s) = 0 by ring, Real.exp_zero,
    mul_one] at h2
  exact h2

end UEDA

namespace FiniteEnergyPlane

open UEDA

private theorem halfCyl_exp_decay_of_hasLoopWind_lt_aux
    (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (hclose : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
      |S (s, t) i j - Sinf (t + c) i j| ≤ η)
    (hds : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
      |iteratedFDeriv ℝ 1 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
      |iteratedFDeriv ℝ 2 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (hζ : IsHalfCylSolution S ζ)
    (hζ0 : TendstoZeroUnif ζ) (k : ℤ)
    (heig : ∀ μ ≥ 0, ∀ e, IsLoopEigen Sinf μ e →
      ∃ k' > k, HasLoopWind (fun t => vecToC (e t)) k')
    (hwind : ∃ s₁ : ℝ, ∀ s ≥ s₁, (∀ t : ℝ, ζ (s, t) ≠ 0) →
      HasLoopWind (fun t => vecToC (ζ (s, t))) k) :
    ∃ δ > 0, ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖ζ (s, t)‖ ≤ C * Real.exp (-(δ * s)) := by
  classical
  by_cases hne : ∃ p : ℝ × ℝ, 0 < p.1 ∧ ζ p ≠ 0
  swap
  · push Not at hne
    refine ⟨1, one_pos, 0, 1, fun s hs t => ?_⟩
    rw [hne (s, t) (lt_of_lt_of_le one_pos hs)]; simp
  obtain ⟨S₀, hS₀⟩ := hζ0 1 one_pos
  obtain ⟨μ, hμ, s₀, hs₀, hF, hα, σ, c, e, hσ, he, hconv⟩ :=
    halfCyl_exists_seq_tendsto_eigen_of_shift_close S hS hSper Sinf hSinf hSinf' hclose hds ζ hζ hne
      1 0 S₀ (fun s hs t => by simpa using hS₀ s hs t)
  have hsm : ContDiffOn ℝ ∞ ζ (Ioi 0 ×ˢ univ) := hζ.1
  have hopen : IsOpen (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hslice : ∀ s > 0, Continuous fun t => ζ (s, t) := fun s hs =>
    hsm.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun t => ⟨hs, trivial⟩
  -- the limiting eigenvalue is negative
  have hμ0 : μ < 0 := by
    rcases hμ.lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨k', hk', hw'⟩ := heig μ h.ge e he
    obtain ⟨s₁, hs₁⟩ := hwind
    have hec : Continuous e := he.1.continuous
    have hene : ∀ t, e t ≠ 0 := fun t h0 => hw'.2.2.1 t (by simp [h0, vecToC, Complex.ext_iff])
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (hec.norm.continuousOn (s := Icc (0:ℝ) 1))
    have hm : 0 < ‖e t₀‖ := norm_pos_iff.2 (hene t₀)
    have hmle : ∀ t, ‖e t₀‖ ≤ ‖e t‖ := fun t => by
      obtain ⟨y, hy, hyt⟩ := he.2.1.exists_mem_Ico₀ zero_lt_one t
      rw [hyt]; exact hmin (Ico_subset_Icc_self hy)
    obtain ⟨j, hj1, hj2⟩ := ((hconv (‖e t₀‖ / 2) (by positivity)).and
      (hσ.eventually_ge_atTop (max s₁ s₀))).exists
    have hσ0 : 0 < σ j := lt_of_lt_of_le hs₀ ((le_max_right _ _).trans hj2)
    set r := (Real.sqrt (∫ x in (0:ℝ)..1, ‖ζ (σ j, x)‖ ^ 2))⁻¹
    have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (hF _ ((le_max_right _ _).trans hj2)))
    have hpos : ∀ t, 0 < ⟪e (t + c j), ζ (σ j, t)⟫ := fun t => by
      have h1 : 0 < ⟪e (t + c j), r • ζ (σ j, t)⟫ :=
        inner_pos_of_close (by linarith [hj1 t, hmle (t + c j)])
      rw [real_inner_smul_right] at h1
      exact pos_of_mul_pos_right h1 hr.le
    have hz : ∀ t, ζ (σ j, t) ≠ 0 := fun t h0 => by
      have := hpos t; rw [h0, inner_zero_right] at this; exact lt_irrefl _ this
    have hw1 := hs₁ (σ j) ((le_max_left _ _).trans hj2) hz
    have hw2 : HasLoopWind (fun t => vecToC (ζ (σ j, t))) k' := by
      refine hasLoopWind_of_re_conj_mul_pos (g := fun t => vecToC (e (t + c j))) ?_ hw1.1 hw1.2.1
        fun t => ?_
      · exact hasLoopWind_comp_add hw' (c j)
      · rw [vecToC_re_conj]; exact hpos t
    have := hasLoopWind_unique hw1 hw2
    omega
  set F : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2 with hFdef
  set D : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..1, ⟪ζ (s, t), fderiv ℝ ζ (s, t) (1, 0)⟫ with hDdef
  have hFd : ∀ s > 0, HasDerivAt F (2 * D s) s := fun s hs => HCL.Fz_hasDerivAt hsm hs
  set a := -μ / 2 with ha
  have ha0 : 0 < a := by simp only [ha]; linarith
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 ((hα.eventually (Iio_mem_nhds (show μ < -a by
    simp only [ha]; linarith))).and (hα.eventually (Ioi_mem_nhds (show 2 * μ < μ by linarith))))
  set s₃ := max s₂ s₀
  have hs₃ : 0 < s₃ := lt_of_lt_of_le hs₀ (le_max_right _ _)
  have hD1 : ∀ s ≥ s₃, D s ≤ -a * F s ∧ 2 * μ * F s ≤ D s := by
    intro s hs
    have hFs : 0 < F s := hF s ((le_max_right _ _).trans hs)
    obtain ⟨h1, h2⟩ := hs₂ s ((le_max_left _ _).trans hs)
    have h1' : D s / F s < -a := h1
    have h2' : 2 * μ < D s / F s := h2
    rw [div_lt_iff₀ hFs] at h1'
    rw [lt_div_iff₀ hFs] at h2'
    exact ⟨h1'.le, h2'.le⟩
  have hdec := decay_of_deriv F D a s₃ (fun s hs => hFd s (lt_of_lt_of_le hs₃ hs))
    (fun s hs => (hD1 s hs).1)
  -- bounds on the coefficients
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t i j, |Sinf t i j| ≤ B := by
    have h : ∀ i j, ∃ B : ℝ, ∀ t, |Sinf t i j| ≤ B := by
      intro i j
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hSinf' i j).continuous.continuousOn (s := Icc (0:ℝ) 1))
      refine ⟨B, fun t => ?_⟩
      obtain ⟨y, hy, hyt⟩ := hSinf.2.1.exists_mem_Ico₀ zero_lt_one t
      rw [hyt]; exact hB y (Ico_subset_Icc_self hy)
    choose Bf hBf using h
    refine ⟨∑ i, ∑ j, |Bf i j|, fun t i j => (hBf i j t).trans ((le_abs_self _).trans ?_)⟩
    exact (Finset.single_le_sum (f := fun j => |Bf i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |Bf i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨s₄, hs₄⟩ := hclose 1 one_pos
  obtain ⟨s₅, hs₅⟩ := hds 1 one_pos
  set s₆ := max s₃ (max s₄ s₅)
  have hs₆ : 0 < s₆ := lt_of_lt_of_le hs₃ (le_max_left _ _)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Sum.inl 0) (Sum.inl 0))
  obtain ⟨M, s₇, hM⟩ := halfCyl_slice_deriv_sq_le_of_logDeriv_bound S hS hSper ζ hζ s₆ (B + 1)
    (2 * |μ| + a) hs₆
    (fun s hs t i j => by
      obtain ⟨r, hr⟩ := hs₄ s ((le_max_left _ _).trans ((le_max_right _ _).trans hs))
      obtain ⟨h1, h2⟩ := hs₅ s ((le_max_right _ _).trans ((le_max_right _ _).trans hs)) t i j
      refine ⟨?_, ?_, ?_⟩
      · have h3 := hr t i j
        have h4 := hB (t + r) i j
        have := abs_sub_abs_le_abs_sub (S (s, t) i j) (Sinf (t + r) i j)
        linarith
      · rw [iteratedFDeriv_one_apply] at h1
        linarith
      · have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × ℝ => S p i j)) (s, t) :=
          (((hS i j).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
            one_ne_zero) (s, t)
        have h3 : fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => S q i j) p (1, 0)) (s, t)
            (1, 0) = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => S p i j)) (s, t) (1, 0) (1, 0) := by
          rw [fderiv_clm_apply hd2 (differentiableAt_const _)]
          simp
        rw [iteratedFDeriv_two_apply] at h2
        rw [h3]; linarith)
    (fun s hs => by
      have hs' : s₃ ≤ s := (le_max_left _ _).trans hs
      have hFs : 0 < F s := hF s ((le_max_right _ _).trans hs')
      obtain ⟨h1, h2⟩ := hD1 s hs'
      show |D s| ≤ (2 * |μ| + a) * F s
      rw [abs_of_neg hμ0, abs_le]
      constructor <;> nlinarith [mul_pos ha0 hFs, mul_pos (neg_pos.2 hμ0) hFs])
  set K := F s₃ * Real.exp (2 * a * s₃) with hK
  have hK0 : 0 ≤ K := mul_nonneg (hF _ (le_max_right _ _)).le (Real.exp_pos _).le
  refine ⟨a, ha0, Real.sqrt K + Real.sqrt (|M| * K), max s₃ s₇, fun s hs t => ?_⟩
  have hs3 : s₃ ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := lt_of_lt_of_le hs₃ hs3
  have hexp : Real.exp (-(2 * a * s)) = Real.exp (-(a * s)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hFle : F s ≤ (Real.sqrt K * Real.exp (-(a * s))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK0, ← hexp]; exact hdec s hs3
  have hdt : ∀ t, HasDerivAt (fun x => ζ (s, x)) (deriv (fun x => ζ (s, x)) t) t := fun t =>
    (((hsm.differentiableOn (by simp)).differentiableAt (x := (s, t))
      (hopen.mem_nhds (mk_mem_prod hs0 (mem_univ t)))).comp t
      (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => (s, x)) t)).hasDerivAt
  have hdc : Continuous (deriv fun x => ζ (s, x)) := by
    have : ContDiff ℝ ∞ (fun x => ζ (s, x)) := contDiff_iff_contDiffAt.2 fun x =>
      ((hsm.contDiffAt (x := (s, x)) (hopen.mem_nhds (mk_mem_prod hs0 (mem_univ x)))).comp x
        (by fun_prop : ContDiffAt ℝ ∞ (fun x : ℝ => (s, x)) x))
    exact this.continuous_deriv (by simp)
  have := sup_le_L2 (fun x => ζ (s, x)) _ hdt hdc (fun x => hζ.2.1 s x)
    (Real.sqrt K * Real.exp (-(a * s))) (Real.sqrt (|M| * K) * Real.exp (-(a * s)))
    (by positivity) (by positivity) hFle (by
      refine (hM s ((le_max_right _ _).trans hs)).trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← hexp]
      have h1 := hdec s hs3
      have h2 : 0 < F s := hF s ((le_max_right _ _).trans hs3)
      calc M * F s ≤ |M| * F s := mul_le_mul_of_nonneg_right (le_abs_self M) h2.le
        _ ≤ |M| * (K * Real.exp (-(2 * a * s))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg M)
        _ = _ := by ring) t
  rw [add_mul]; exact this

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution
    (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (hclose : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
      |S (s, t) i j - Sinf (t + c) i j| ≤ η)
    (hds : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
      |iteratedFDeriv ℝ 1 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
      |iteratedFDeriv ℝ 2 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (hζ : IsHalfCylSolution S ζ)
    (hζ0 : TendstoZeroUnif ζ) (k : ℤ)
    (heig : ∀ μ ≥ 0, ∀ e, IsLoopEigen Sinf μ e →
      ∃ k' > k, HasLoopWind (fun t => vecToC (e t)) k')
    (hwind : ∃ s₁ : ℝ, ∀ s ≥ s₁, (∀ t : ℝ, ζ (s, t) ≠ 0) →
      HasLoopWind (fun t => vecToC (ζ (s, t))) k) :
    ∃ δ > 0, ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖ζ (s, t)‖ ≤ C * Real.exp (-(δ * s)) :=
  halfCyl_exp_decay_of_hasLoopWind_lt_aux S hS hSper Sinf hSinf hSinf' hclose hds ζ hζ hζ0 k heig hwind

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `S` be smooth and `1`-periodic in `t`, with values in `2 × 2` matrices, such that for every
`η > 0` and all large `s` the slice `S(s, ·)` is uniformly `η`-close to some phase shift
`S∞(· + c)` of a smooth symmetric loop `S∞` (the shift `c` may depend on `s`), and such that the
first two `s`-derivatives of `S` tend to `0` uniformly. Let `ζ` be a solution of
`∂ₛζ + J₀ ∂ₜζ + S ζ = 0` that tends to `0` uniformly. Suppose that for some integer `k` every
eigenfunction of `-J₀ ∂ₜ - S∞` with eigenvalue `μ ≥ 0` has winding number greater than `k`, and
that for large `s` every slice `ζ(s, ·)` without zeros has winding number `k`. Then `ζ` decays
exponentially. The loop `S∞` may be degenerate. -/
theorem halfCyl_exp_decay_of_hasLoopWind_lt
    (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (hclose : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
      |S (s, t) i j - Sinf (t + c) i j| ≤ η)
    (hds : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
      |iteratedFDeriv ℝ 1 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
      |iteratedFDeriv ℝ 2 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (hζ : IsHalfCylSolution S ζ)
    (hζ0 : TendstoZeroUnif ζ) (k : ℤ)
    (heig : ∀ μ ≥ 0, ∀ e, IsLoopEigen Sinf μ e →
      ∃ k' > k, HasLoopWind (fun t => vecToC (e t)) k')
    (hwind : ∃ s₁ : ℝ, ∀ s ≥ s₁, (∀ t : ℝ, ζ (s, t) ≠ 0) →
      HasLoopWind (fun t => vecToC (ζ (s, t))) k) :
    ∃ δ > 0, ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖ζ (s, t)‖ ≤ C * Real.exp (-(δ * s)) := by
  first
  | exact _root_.solution S hS hSper Sinf hSinf hSinf' hclose hds ζ hζ hζ0 k heig hwind
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
