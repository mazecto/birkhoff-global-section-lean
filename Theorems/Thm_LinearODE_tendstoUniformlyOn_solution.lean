import Mathlib

section


open Filter Topology Set
open scoped ContDiff NNReal
open scoped NNReal

namespace BA

private theorem gron_tendsto (K M : ℝ) : Tendsto (fun η : ℝ => gronwallBound η K (η + η) M) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun η : ℝ => gronwallBound η K (η + η) M) := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  have h := hc.tendsto 0
  simpa [gronwallBound_ε0_δ0] using h

end BA

namespace LinearODE

private theorem tendstoUniformlyOn_solution_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {As : ℕ → ℝ → E →L[ℝ] E} {M : ℝ} (hA : ContinuousOn A (Icc 0 M))
    (hAs : TendstoUniformlyOn As A atTop (Icc 0 M)) {x : ℝ → E} {xs : ℕ → ℝ → E}
    (hx : ∀ t ∈ Icc 0 M, HasDerivAt x (A t (x t)) t)
    (hxs : ∀ k, ∀ t ∈ Icc 0 M, HasDerivAt (xs k) (As k t (xs k t)) t)
    (h0 : Tendsto (fun k => xs k 0) atTop (𝓝 (x 0))) :
    TendstoUniformlyOn xs x atTop (Icc 0 M) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := x) (s := Icc 0 M) (fun t ht => (hx t ht).continuousAt.continuousWithinAt)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set K : ℝ := |C| + 1 with hK
  have hK0 : 0 < K := by positivity
  have h1 := (BA.gron_tendsto K M).eventually (gt_mem_nhds hε)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h1
  set η := r / 2 with hη
  have hη0 : 0 < η := by positivity
  have hg : gronwallBound η K (η + η) M < ε := hr' (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη0]; linarith)
  have hB1 : 0 < |B| + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hAs 1 one_pos,
    Metric.tendstoUniformlyOn_iff.1 hAs (η / (|B| + 1)) (by positivity),
    Metric.tendsto_nhds.1 h0 η hη0] with k hk1 hk2 hk3 t ht
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => xs k t - x t)
    (f' := fun t => As k t (xs k t) - A t (x t)) (δ := η) (K := K) (ε := η + η) (a := 0) (b := M)
    (fun t ht => ((hxs k t ht).continuousAt.sub (hx t ht).continuousAt).continuousWithinAt)
    (fun t ht => ((hxs k t (Ico_subset_Icc_self ht)).sub
      (hx t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (by rw [← dist_eq_norm]; exact hk3.le) ?_ t ht
  · rw [dist_comm, dist_eq_norm]
    refine (hb.trans ?_).trans_lt hg
    exact gronwallBound_mono hη0.le (by positivity) hK0.le (by linarith [ht.2])
  · intro t ht
    have ht' := Ico_subset_Icc_self ht
    have e : As k t (xs k t) - A t (x t) = As k t (xs k t - x t) + (As k t - A t) (x t) := by
      simp
    have n1 : ‖As k t - A t‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hk1 t ht'
    have n2 : ‖As k t - A t‖ < η / (|B| + 1) := by
      rw [← dist_eq_norm, dist_comm]; exact hk2 t ht'
    have n3 : ‖As k t‖ ≤ K := by
      have := norm_add_le (As k t - A t) (A t)
      rw [sub_add_cancel] at this
      linarith [hC t ht', le_abs_self C]
    have n4 : ‖(As k t - A t) (x t)‖ ≤ η := by
      refine ((As k t - A t).le_opNorm _).trans ?_
      calc ‖As k t - A t‖ * ‖x t‖ ≤ η / (|B| + 1) * (|B| + 1) :=
            mul_le_mul n2.le (by linarith [hB t ht', le_abs_self B]) (norm_nonneg _) (by positivity)
        _ = η := by field_simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have n5 := ((As k t).le_opNorm (xs k t - x t)).trans
      (mul_le_mul_of_nonneg_right n3 (norm_nonneg _))
    linarith

end LinearODE

open LinearODE

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {As : ℕ → ℝ → E →L[ℝ] E} {M : ℝ} (hA : ContinuousOn A (Icc 0 M))
    (hAs : TendstoUniformlyOn As A atTop (Icc 0 M)) {x : ℝ → E} {xs : ℕ → ℝ → E}
    (hx : ∀ t ∈ Icc 0 M, HasDerivAt x (A t (x t)) t)
    (hxs : ∀ k, ∀ t ∈ Icc 0 M, HasDerivAt (xs k) (As k t (xs k t)) t)
    (h0 : Tendsto (fun k => xs k 0) atTop (𝓝 (x 0))) :
    TendstoUniformlyOn xs x atTop (Icc 0 M) :=
  tendstoUniformlyOn_solution_aux hA hAs hx hxs h0

end

open Filter Topology Set
open scoped ContDiff NNReal

namespace LinearODE

/-- If the coefficients `As k → A` uniformly on `[0, M]` and the initial values converge, then the solutions
of `x' = As k(t) x` converge uniformly on `[0, M]` to the solution of `x' = A(t) x`. -/
theorem tendstoUniformlyOn_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {As : ℕ → ℝ → E →L[ℝ] E} {M : ℝ} (hA : ContinuousOn A (Icc 0 M))
    (hAs : TendstoUniformlyOn As A atTop (Icc 0 M)) {x : ℝ → E} {xs : ℕ → ℝ → E}
    (hx : ∀ t ∈ Icc 0 M, HasDerivAt x (A t (x t)) t)
    (hxs : ∀ k, ∀ t ∈ Icc 0 M, HasDerivAt (xs k) (As k t (xs k t)) t)
    (h0 : Tendsto (fun k => xs k 0) atTop (𝓝 (x 0))) :
    TendstoUniformlyOn xs x atTop (Icc 0 M) := by
  first
  | exact _root_.solution hA hAs hx hxs h0
  | (apply _root_.solution <;> assumption)

end LinearODE
