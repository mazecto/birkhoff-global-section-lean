import Mathlib
import Theorems.Thm_SmoothAnalysis_contDiffAt_of_implicit_eq

section


open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOC_inv
section
open Set Filter Topology
open scoped ContDiff
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem contDiffAt_of_implicit {Ψ : E → E} {g k : G → E} {y : G} (hΨ : ContDiffAt ℝ ∞ Ψ (g y))
    (hinj : ∀ v, fderiv ℝ Ψ (g y) v = 0 → v = 0) (hg : ContinuousAt g y) (hk : ContDiffAt ℝ ∞ k y)
    (h : ∀ᶠ z in 𝓝 y, Ψ (g z) = k z) : ContDiffAt ℝ ∞ g y := SmoothAnalysis.contDiffAt_of_implicit_eq hΨ hinj hg hk h

end

-- part KOC_cut
section
open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- the cut-off as a function on the plane -/
private theorem contDiff_radial {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (h1 : ∀ t ≤ 1 / 10, χ t = 1) : ContDiff ℝ ∞ fun n : ℂ => χ ‖n‖ := by
  refine contDiff_iff_contDiffAt.2 fun n => ?_
  by_cases hn : n = 0
  · have : (fun n : ℂ => χ ‖n‖) =ᶠ[𝓝 n] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds n (by norm_num : (0:ℝ) < 1 / 10)] with m hm
      rw [hn, mem_ball_zero_iff] at hm; exact h1 _ hm.le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact h.contDiffAt.comp n (contDiffAt_norm ℝ hn)

private theorem radial_lip {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (hb : ∀ t, |deriv χ t| ≤ 11 / 3) (m n : ℂ) : |χ ‖m‖ - χ ‖n‖| ≤ 11 / 3 * ‖m - n‖ := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := χ) (s := univ) (C := 11 / 3) (x := ‖n‖) (y := ‖m‖)
    (fun x _ => h.differentiable (by simp) x) (fun x _ => hb x) convex_univ trivial trivial
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num))

end

-- part KOC_gi
section
open Set Filter Topology
open scoped ContDiff NNReal

/-- The map `n ↦ n + χ(‖n‖) q` has a smooth inverse, jointly in the value and in `q`, for `‖q‖ < 1/5`. -/
private theorem exists_glue_inverse {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (hb : ∀ t, |deriv χ t| ≤ 11 / 3) (h1 : ∀ t ≤ 1 / 10, χ t = 1)
    (h01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) :
    ∃ N : ℂ × ℂ → ℂ, (∀ v q, ‖q‖ < 1 / 5 → N (v, q) + χ ‖N (v, q)‖ * q = v) ∧ (∀ n q : ℂ, ‖q‖ < 1 / 5 → N (n + χ ‖n‖ * q, q) = n) ∧
      ∀ v q, ‖q‖ < 1 / 5 → ContDiffAt ℝ ∞ N (v, q) := by
  classical
  have lip := radial_lip h hb
  have uniq : ∀ (m n q : ℂ), ‖q‖ < 1 / 5 → m + χ ‖m‖ * q = n + χ ‖n‖ * q → m = n := by
    intro m n q hq he
    have e : m - n = -(((χ ‖m‖ - χ ‖n‖ : ℝ) : ℂ) * q) := by push_cast; linear_combination he
    have h2 : ‖m - n‖ ≤ 11 / 3 * ‖m - n‖ * (1 / 5) := by
      conv_lhs => rw [e]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (lip m n) hq.le (norm_nonneg _) (by positivity)
    have : ‖m - n‖ = 0 := le_antisymm (by linarith [norm_nonneg (m - n)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have ex : ∀ w : ℂ × ℂ, ‖w.2‖ < 1 / 5 → ∃ n : ℂ, n + χ ‖n‖ * w.2 = w.1 := by
    intro w hq
    have hK : ContractingWith (11 / 15 : ℝ≥0) fun n : ℂ => w.1 - χ ‖n‖ * w.2 := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun m n => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, show w.1 - χ ‖m‖ * w.2 - (w.1 - χ ‖n‖ * w.2) = -(((χ ‖m‖ - χ ‖n‖ : ℝ) : ℂ) * w.2) by push_cast; ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul (lip m n) hq.le (norm_nonneg _) (by positivity)
      push_cast; linarith
    refine ⟨hK.fixedPoint _, ?_⟩
    have := hK.fixedPoint_isFixedPt
    rw [Function.IsFixedPt] at this
    nth_rewrite 1 [← this]; ring
  choose! N hN using ex
  have hN' : ∀ v q, ‖q‖ < 1 / 5 → N (v, q) + χ ‖N (v, q)‖ * q = v := fun v q hq => hN (v, q) hq
  refine ⟨N, hN', fun n q hq => uniq _ _ q hq (hN' _ q hq), fun v q hq => ?_⟩
  have hρ := contDiff_radial h h1
  have hU : ∀ᶠ w : ℂ × ℂ in 𝓝 (v, q), ‖w.2‖ < 1 / 5 := (continuous_norm.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hq)
  -- continuity
  have hc : ContinuousAt N (v, q) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨r, hr, hU2⟩ := Metric.eventually_nhds_iff.1 hU
    refine ⟨min r (ε / 8), lt_min hr (by linarith), fun {w} hw => ?_⟩
    have hw2 := hU2 (hw.trans_le (min_le_left _ _))
    have hw3 := hw.trans_le (min_le_right _ _)
    obtain ⟨v', q'⟩ := w
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hw3
    obtain ⟨d1, d2⟩ := hw3
    simp only at d1 d2 hw2
    have e1 := hN' v q hq
    have e2 := hN' v' q' hw2
    rw [dist_eq_norm]
    set m := N (v', q')
    set n := N (v, q)
    have e : m - n = (v' - v) - (((χ ‖m‖ - χ ‖n‖ : ℝ) : ℂ) * q + ((χ ‖m‖ : ℝ) : ℂ) * (q' - q)) := by
      push_cast; linear_combination e2 - e1
    have b1 : ‖((χ ‖m‖ - χ ‖n‖ : ℝ) : ℂ) * q‖ ≤ 11 / 3 * ‖m - n‖ * (1 / 5) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul (lip m n) hq.le (norm_nonneg _) (by positivity)
    have b2 : ‖((χ ‖m‖ : ℝ) : ℂ) * (q' - q)‖ ≤ 1 * ‖q' - q‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h01 _).1]; exact mul_le_mul_of_nonneg_right (h01 _).2 (norm_nonneg _)
    have b3 : ‖m - n‖ ≤ ‖v' - v‖ + (11 / 3 * ‖m - n‖ * (1 / 5) + 1 * ‖q' - q‖) := by
      conv_lhs => rw [e]
      exact (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add b1 b2)) _)
    linarith
  -- smoothness
  have hsm : ContDiff ℝ ∞ (fun w : ℂ × ℂ => (w.1 + ((χ ‖w.1‖ : ℝ) : ℂ) * w.2, w.2)) :=
    (contDiff_fst.add ((Complex.ofRealCLM.contDiff.comp (hρ.comp contDiff_fst)).mul contDiff_snd)).prodMk contDiff_snd
  have key := contDiffAt_of_implicit (Ψ := fun w : ℂ × ℂ => (w.1 + ((χ ‖w.1‖ : ℝ) : ℂ) * w.2, w.2)) (g := fun w => (N w, w.2)) (k := id)
    (y := (v, q)) hsm.contDiffAt (fun d hd => ?_) (hc.prodMk continuousAt_snd) contDiffAt_id ?_
  · exact key.fst
  · set n := N (v, q)
    have dρ := (hρ.differentiable (by simp) n).hasFDerivAt
    have bρ : ‖fderiv ℝ (fun n : ℂ => χ ‖n‖) n‖ ≤ 11 / 3 := by
      have hl : LipschitzWith (11 / 3 : ℝ≥0) fun n : ℂ => χ ‖n‖ := LipschitzWith.of_dist_le_mul fun a b => by
        rw [Real.dist_eq, dist_eq_norm]; push_cast; exact lip a b
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := n) hl
      simpa using this
    have h1' : HasFDerivAt (fun w : ℂ × ℂ => χ ‖w.1‖) ((fderiv ℝ (fun n : ℂ => χ ‖n‖) n).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (n, q) :=
      HasFDerivAt.comp (n, q) (g := fun n : ℂ => χ ‖n‖) dρ hasFDerivAt_fst
    have h2' := Complex.ofRealCLM.hasFDerivAt.comp (n, q) h1'
    have h3' := (hasFDerivAt_fst (𝕜 := ℝ) (p := (n, q))).add (h2'.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := (n, q))))
    have h4' := h3'.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (n, q)))
    have hd' := h4'.fderiv
    change fderiv ℝ (fun w : ℂ × ℂ => (w.1 + ((χ ‖w.1‖ : ℝ) : ℂ) * w.2, w.2)) (n, q) = _ at hd'
    change fderiv ℝ (fun w : ℂ × ℂ => (w.1 + ((χ ‖w.1‖ : ℝ) : ℂ) * w.2, w.2)) (n, q) d = 0 at hd
    rw [hd'] at hd
    obtain ⟨d1, d2⟩ := d
    have q2 : d2 = 0 := congrArg Prod.snd hd
    subst q2
    have q1 := congrArg Prod.fst hd
    simp at q1
    have q3 : d1 = -(((fderiv ℝ (fun n : ℂ => χ ‖n‖) n d1 : ℝ) : ℂ) * q) := by linear_combination q1
    have q4 : ‖d1‖ ≤ 11 / 3 * ‖d1‖ * (1 / 5) := by
      conv_lhs => rw [q3]
      rw [norm_neg, norm_mul, Complex.norm_real]
      exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right bρ (norm_nonneg _))) hq.le (norm_nonneg _) (by positivity)
    have : ‖d1‖ = 0 := le_antisymm (by linarith [norm_nonneg d1]) (norm_nonneg _)
    rw [norm_eq_zero.1 this]; rfl
  · filter_upwards [hU] with w hw
    exact Prod.ext (hN w hw) rfl

end

end BirkhoffGlobalSection.LaunchBound

namespace SmoothAnalysis
end SmoothAnalysis

open SmoothAnalysis

private theorem solution {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (hb : ∀ t, |deriv χ t| ≤ 11 / 3)
    (h1 : ∀ t ≤ 1 / 10, χ t = 1) (h01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) :
    ∃ N : ℂ × ℂ → ℂ, (∀ v q, ‖q‖ < 1 / 5 → N (v, q) + χ ‖N (v, q)‖ * q = v) ∧ (∀ n q : ℂ, ‖q‖ < 1 / 5 → N (n + χ ‖n‖ * q, q) = n) ∧
      ∀ v q, ‖q‖ < 1 / 5 → ContDiffAt ℝ ∞ N (v, q) :=
  BirkhoffGlobalSection.LaunchBound.exists_glue_inverse h hb h1 h01

end

open scoped ContDiff

namespace SmoothAnalysis

/-- For a smooth radial cut-off `χ` with slope at most `11/3`, the map `n ↦ n + χ(|n|) q` of the plane has an inverse that is smooth jointly in
the value and in the shift `q`, for `|q| < 1/5`. -/
theorem exists_contDiffAt_inverse_radial_shift {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (hb : ∀ t, |deriv χ t| ≤ 11 / 3)
    (h1 : ∀ t ≤ 1 / 10, χ t = 1) (h01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) :
    ∃ N : ℂ × ℂ → ℂ, (∀ v q, ‖q‖ < 1 / 5 → N (v, q) + χ ‖N (v, q)‖ * q = v) ∧ (∀ n q : ℂ, ‖q‖ < 1 / 5 → N (n + χ ‖n‖ * q, q) = n) ∧
      ∀ v q, ‖q‖ < 1 / 5 → ContDiffAt ℝ ∞ N (v, q) := by
  first
  | exact _root_.solution h hb h1 h01
  | (apply _root_.solution <;> assumption)

end SmoothAnalysis
