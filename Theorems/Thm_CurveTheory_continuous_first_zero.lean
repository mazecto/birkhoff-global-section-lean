import Mathlib

section


open Set

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOL_angle
section
open Set MeasureTheory intervalIntegral

/-- The first zero of a family of functions that cross zero upwards depends continuously on the parameter. -/
private theorem continuous_first_crossing {G : ℝ → ℝ → ℝ} (cG : Continuous (Function.uncurry G)) {T : ℝ → ℝ} (T0 : ∀ l, 0 < T l)
    (G0 : ∀ l, G l (T l) = 0) (Gn : ∀ l, ∀ t ∈ Ico 0 (T l), G l t < 0) (Gd : ∀ l, ∃ g, 0 < g ∧ HasDerivAt (G l) g (T l)) : Continuous T := by
  refine continuous_iff_continuousAt.2 fun l₀ => tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hK : ∀ t ∈ Icc 0 (max a 0), ∀ᶠ q : ℝ × ℝ in nhds l₀ ×ˢ nhds t, G q.1 q.2 < 0 := fun t ht => by
      rw [← nhds_prod_eq]
      exact (cG.continuousAt (x := (l₀, t))).eventually (gt_mem_nhds (Gn l₀ t ⟨ht.1, ht.2.trans_lt (max_lt ha (T0 l₀))⟩))
    have := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := l₀) (K := Icc 0 (max a 0)) (P := fun l t => G l t < 0)
      (fun t ht => by rw [nhds_prod_eq]; exact hK t ht)
    filter_upwards [this] with l hl
    by_contra h
    exact (hl (T l) ⟨(T0 l).le, (not_lt.1 h).trans (le_max_left _ _)⟩).ne (G0 l)
  · obtain ⟨g, hg, hd⟩ := Gd l₀
    have h1 := ((hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hg)).filter_mono (nhdsGT_le_nhdsNE (T l₀))
    obtain ⟨t, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT hb)).exists
    rw [slope_def_field, G0, sub_zero] at h2
    have h4 : 0 < G l₀ t := by
      have := mul_pos h2 (sub_pos.2 h3.1)
      rwa [div_mul_cancel₀ _ (sub_pos.2 h3.1).ne'] at this
    have h5 : ∀ᶠ l in nhds l₀, 0 < G l t :=
      ((cG.comp (Continuous.prodMk continuous_id continuous_const)).continuousAt (x := l₀)).eventually (lt_mem_nhds h4)
    filter_upwards [h5] with l hl
    by_contra h
    exact absurd (Gn l t ⟨((T0 l₀).trans h3.1).le, h3.2.trans_le (not_lt.1 h)⟩) (not_lt.2 hl.le)

end

end BirkhoffGlobalSection.LaunchBound

namespace CurveTheory
end CurveTheory

open CurveTheory

private theorem solution {G : ℝ → ℝ → ℝ} (cG : Continuous (Function.uncurry G)) {T : ℝ → ℝ} (T0 : ∀ l, 0 < T l)
    (G0 : ∀ l, G l (T l) = 0) (Gn : ∀ l, ∀ t ∈ Ico 0 (T l), G l t < 0) (Gd : ∀ l, ∃ g, 0 < g ∧ HasDerivAt (G l) g (T l)) :
    Continuous T :=
  BirkhoffGlobalSection.LaunchBound.continuous_first_crossing cG T0 G0 Gn Gd

end

open Set

namespace CurveTheory

/-- The first zero of a function that depends continuously on a parameter is a continuous function of the parameter, if the function crosses zero
there with positive slope. -/
theorem continuous_first_zero {G : ℝ → ℝ → ℝ} (cG : Continuous (Function.uncurry G)) {T : ℝ → ℝ} (T0 : ∀ l, 0 < T l)
    (G0 : ∀ l, G l (T l) = 0) (Gn : ∀ l, ∀ t ∈ Ico 0 (T l), G l t < 0) (Gd : ∀ l, ∃ g, 0 < g ∧ HasDerivAt (G l) g (T l)) :
    Continuous T := by
  first
  | exact _root_.solution cG T0 G0 Gn Gd
  | (apply _root_.solution <;> assumption)

end CurveTheory
