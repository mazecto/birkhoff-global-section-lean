import Mathlib
import Theorems.Thm_LinearODE_tendstoUniformlyOn_solution

section


open Filter Topology Set

namespace LinearODE

private theorem hasDerivAt_pairing_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) {A B : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) {ε₀ : ℝ}
    (hskew : ∀ t ∈ Icc 0 T, ∀ u v : E,
      Ω ((A t + ε₀ • B t) u) v + Ω u ((A t + ε₀ • B t) v) = 0)
    {w : ℝ → E} (hw : ∀ t ∈ Icc 0 T, HasDerivAt w ((A t + ε₀ • B t) (w t)) t)
    {x : ℝ → ℝ → E} {v : E} (hx0 : ∀ ε, x ε 0 = v)
    (hx : ∀ ε, ∀ t ∈ Icc 0 T, HasDerivAt (x ε) ((A t + ε • B t) (x ε t)) t) :
    HasDerivAt (fun ε => Ω (w T) (x ε T)) (∫ t in (0 : ℝ)..T, Ω (w t) (B t (x ε₀ t))) ε₀ := by
  have hI : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  have hwc : ContinuousOn w (Icc 0 T) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hxc : ∀ ε, ContinuousOn (x ε) (Icc 0 T) := fun ε t ht =>
    (hx ε t ht).continuousAt.continuousWithinAt
  have hic : ∀ ε, ContinuousOn (fun t => Ω (w t) (B t (x ε t))) (Icc 0 T) := fun ε =>
    (Ω.continuous.comp_continuousOn hwc).clm_apply (hB.clm_apply (hxc ε))
  set I : ℝ → ℝ := fun ε => ∫ t in (0 : ℝ)..T, Ω (w t) (B t (x ε t)) with hIdef
  have hid : ∀ ε, Ω (w T) (x ε T) = Ω (w 0) v + (ε - ε₀) * I ε := by
    intro ε
    have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t => Ω (w t) (x ε t))
        ((ε - ε₀) * Ω (w t) (B t (x ε t))) t := by
      intro t ht
      rw [hI] at ht
      have h1 := (Ω.hasFDerivAt.comp_hasDerivAt t (hw t ht)).clm_apply (hx ε t ht)
      refine h1.congr_deriv ?_
      have h2 := hskew t ht (w t) (x ε t)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul,
        smul_eq_mul, Function.comp_apply] at h2 ⊢
      linear_combination h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((hic ε).const_smul (ε - ε₀)).mono hI.le).intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at h3
    rw [hx0] at h3
    simp only [hIdef]
    linarith
  -- continuity of `I` at `ε₀`
  have hIc : Tendsto I (𝓝 ε₀) (𝓝 (I ε₀)) := by
    refine tendsto_of_seq_tendsto fun e he => ?_
    have hBb : ∃ C, ∀ t ∈ Icc 0 T, ‖B t‖ ≤ C := isCompact_Icc.exists_bound_of_continuousOn hB
    have hWb : ∃ C, ∀ t ∈ Icc 0 T, ‖Ω (w t)‖ ≤ C :=
      isCompact_Icc.exists_bound_of_continuousOn (Ω.continuous.comp_continuousOn hwc)
    obtain ⟨C, hC⟩ := hBb
    obtain ⟨C', hC'⟩ := hWb
    have hu : ∀ {F : Type _} [NormedAddCommGroup F] {fs : ℕ → ℝ → F} {f : ℝ → F} {b : ℕ → ℝ},
        (∀ n, ∀ t ∈ Icc 0 T, ‖fs n t - f t‖ ≤ b n) → Tendsto b atTop (𝓝 0) →
        TendstoUniformlyOn fs f atTop (Icc 0 T) := by
      intro F _ fs f b h hb
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [hb.eventually (gt_mem_nhds hδ)] with n hn t ht
      rw [dist_comm, dist_eq_norm]
      exact (h n t ht).trans_lt hn
    have hA' : TendstoUniformlyOn (fun n t => A t + e n • B t) (fun t => A t + ε₀ • B t) atTop
        (Icc 0 T) := by
      refine hu (b := fun n => |e n - ε₀| * C) (fun n t ht => ?_) ?_
      · rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC t ht) (abs_nonneg _)
      · have : Tendsto (fun n => |e n - ε₀| * C) atTop (𝓝 (|ε₀ - ε₀| * C)) :=
          ((he.sub_const _).abs).mul_const _
        simpa using this
    have hs := tendstoUniformlyOn_solution (hA.add (hB.const_smul ε₀)) hA' (hx ε₀)
      (fun n => hx (e n)) (by simp [hx0])
    have hF : TendstoUniformlyOn (fun n t => Ω (w t) (B t (x (e n) t)))
        (fun t => Ω (w t) (B t (x ε₀ t))) atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff] at hs ⊢
      intro δ hδ
      have hCp : 0 < |C'| * |C| + 1 := by positivity
      filter_upwards [hs (δ / (|C'| * |C| + 1)) (by positivity)] with n hn t ht
      have h1 := hn t ht
      rw [dist_eq_norm] at h1 ⊢
      rw [← map_sub, ← map_sub]
      have h2 : ‖Ω (w t) (B t (x ε₀ t - x (e n) t))‖ ≤ |C'| * |C| * ‖x ε₀ t - x (e n) t‖ := by
        refine ((Ω (w t)).le_opNorm _).trans ?_
        rw [mul_assoc]
        refine mul_le_mul ((hC' t ht).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
        exact ((B t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hC t ht).trans (le_abs_self _)) (norm_nonneg _))
      have h3 := (lt_div_iff₀ hCp).1 h1
      nlinarith [norm_nonneg (x ε₀ t - x (e n) t)]
    rw [← hI] at hF
    exact hF.tendsto_intervalIntegral_of_continuousOn
      (Eventually.of_forall fun n => (hic (e n)).mono hI.le)
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hIc.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ε - ε₀ ≠ 0 := sub_ne_zero.2 hε
  rw [slope_def_field, hid ε, hid ε₀]
  field_simp
  ring

end LinearODE

open LinearODE

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) {A B : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) {ε₀ : ℝ}
    (hskew : ∀ t ∈ Icc 0 T, ∀ u v : E,
      Ω ((A t + ε₀ • B t) u) v + Ω u ((A t + ε₀ • B t) v) = 0)
    {w : ℝ → E} (hw : ∀ t ∈ Icc 0 T, HasDerivAt w ((A t + ε₀ • B t) (w t)) t)
    {x : ℝ → ℝ → E} {v : E} (hx0 : ∀ ε, x ε 0 = v)
    (hx : ∀ ε, ∀ t ∈ Icc 0 T, HasDerivAt (x ε) ((A t + ε • B t) (x ε t)) t) :
    HasDerivAt (fun ε => Ω (w T) (x ε T)) (∫ t in (0 : ℝ)..T, Ω (w t) (B t (x ε₀ t))) ε₀ :=
  hasDerivAt_pairing_aux Ω hT hA hB hskew hw hx0 hx

end

open Filter Topology Set

namespace LinearODE

/-- Let `x_ε` solve `x' = (A(t) + ε B(t)) x` on `[0, T]` with `x_ε(0) = v` independent of `ε`, let `w` solve
the equation for `ε = ε₀`, and let `Ω` be a bounded bilinear form for which `A(t) + ε₀ B(t)` is skew. Then
`ε ↦ Ω(w(T), x_ε(T))` has derivative `∫₀ᵀ Ω(w(t), B(t) x_{ε₀}(t)) dt` at `ε₀`. -/
theorem hasDerivAt_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) {A B : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) {ε₀ : ℝ}
    (hskew : ∀ t ∈ Icc 0 T, ∀ u v : E,
      Ω ((A t + ε₀ • B t) u) v + Ω u ((A t + ε₀ • B t) v) = 0)
    {w : ℝ → E} (hw : ∀ t ∈ Icc 0 T, HasDerivAt w ((A t + ε₀ • B t) (w t)) t)
    {x : ℝ → ℝ → E} {v : E} (hx0 : ∀ ε, x ε 0 = v)
    (hx : ∀ ε, ∀ t ∈ Icc 0 T, HasDerivAt (x ε) ((A t + ε • B t) (x ε t)) t) :
    HasDerivAt (fun ε => Ω (w T) (x ε T)) (∫ t in (0 : ℝ)..T, Ω (w t) (B t (x ε₀ t))) ε₀ := by
  first
  | exact _root_.solution Ω hT hA hB hskew hw hx0 hx
  | (apply _root_.solution <;> assumption)

end LinearODE
