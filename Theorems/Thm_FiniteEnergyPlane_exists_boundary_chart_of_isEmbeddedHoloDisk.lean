import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_leftInverse_of_injOn
import Theorems.Thm_FiniteEnergyPlane_exists_bound_taylorChart_of_hasCompactSupport

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem bchm_ccwLoop_continuous : Continuous (ccwLoop 1) := by
  unfold ccwLoop
  have h1 : Continuous (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
  exact continuous_const.mul (Complex.continuous_exp.comp (h1.mul continuous_const))

private theorem bchm_norm_ccwLoop_one (s : ℝ) : ‖ccwLoop 1 s‖ = 1 := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [Complex.norm_exp_ofReal_mul_I]

private theorem bchm_ccwLoop_periodic : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem bchm_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Differentiable ℝ f) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (a b : E) : ‖f a - f b‖ ≤ C * ‖a - b‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x) (fun x _ => hC x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)

private theorem exists_boundary_chart_of_isEmbeddedHoloDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ (r K : ℝ) (Φ : ℂ × V 1 → V 1) (γ : ℝ → V 1 → ℂ), 0 < r ∧ 0 ≤ K ∧
      ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
        fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1)) ∧
      Continuous (fun q : ℝ × V 1 => γ q.1 q.2) ∧
      (∀ t v, ‖γ t v - c₀ t‖ ≤ K * ‖v‖) ∧
      (∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
        γ t v ∈ ball (0 : ℂ) 1 ∧ Φ (ccwLoop 1 t, v) = e (γ t v)) ∧
      ∀ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ < r) →
        ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖Φ (z, ξ z) - u₀ z‖ ≤ K * ‖ξ z‖ ∧
          ‖fderivWithin ℝ (fun w => Φ (w, ξ w)) (closedBall 0 1) z -
              fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤
            K * (‖ξ z‖ + ‖fderivWithin ℝ ξ (closedBall 0 1) z‖) := by
  obtain ⟨heC, hρ, -, hinjρ, hdinjρ⟩ := he
  have hu₀s : ContDiffOn ℝ ∞ u₀ (closedBall 0 1) := by
    have := hu₀.1.2.1; simpa using this
  -- a smooth compactly supported left inverse `p` of `e` on the closed disk of radius `ρ₁`
  set ρ₁ := (1 + ρ) / 2 with hρ₁
  have hρ₁1 : 1 < ρ₁ := by rw [hρ₁]; linarith
  have hρ₁ρ : closedBall (0 : ℂ) ρ₁ ⊆ ball 0 ρ :=
    closedBall_subset_ball (by rw [hρ₁]; linarith)
  obtain ⟨p, hp, hpc, hpe⟩ := exists_contDiff_hasCompactSupport_leftInverse_of_injOn e heC
    (closedBall 0 ρ₁) (isCompact_closedBall 0 ρ₁) (hinjρ.mono hρ₁ρ)
    (fun c hc => hdinjρ c (hρ₁ρ hc))
  have hpd : Differentiable ℝ p := hp.differentiable (by simp)
  have hed : Differentiable ℝ e := heC.differentiable (by simp)
  -- the derivative of `p` at `e c` is a left inverse of `De(c)` for `|c| < ρ₁`
  have hpe' : ∀ c ∈ ball (0 : ℂ) ρ₁, ∀ w : ℂ, fderiv ℝ p (e c) (fderiv ℝ e c w) = w := by
    intro c hc w
    have hev : (p ∘ e) =ᶠ[𝓝 c] id := by
      filter_upwards [isOpen_ball.mem_nhds hc] with x hx
      exact hpe x (ball_subset_closedBall hx)
    have h1 : fderiv ℝ (p ∘ e) c = ContinuousLinearMap.id ℝ ℂ := by
      rw [hev.fderiv_eq, fderiv_id]
    rw [fderiv_comp c (hpd (e c)) (hed c)] at h1
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h1
    simpa using this
  set F : V 1 → V 1 := fun y => e (p y) - e 0 with hFdef
  have hF : ContDiff ℝ ∞ F := (heC.comp hp).sub contDiff_const
  have hFc : HasCompactSupport F := by
    have := hpc.comp_left (g := fun c => e c - e 0) (by simp)
    exact this
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hDF : ∀ c ∈ ball (0 : ℂ) ρ₁, ∀ w : ℂ,
      fderiv ℝ F (e c) (fderiv ℝ e c w) = fderiv ℝ e c w := by
    intro c hc w
    have h1 : fderiv ℝ F (e c) = (fderiv ℝ e (p (e c))).comp (fderiv ℝ p (e c)) := by
      rw [hFdef, fderiv_sub_const]
      exact fderiv_comp (e c) (hed (p (e c))) (hpd (e c))
    rw [h1, ContinuousLinearMap.comp_apply, hpe' c hc w, hpe c (ball_subset_closedBall hc)]
  obtain ⟨K₁, hK₁, hTAY⟩ := exists_bound_taylorChart_of_hasCompactSupport F hF hFc u₀ hu₀s
  -- a bound for `Dp`
  obtain ⟨Mp₀, hMp₀⟩ := (hp.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hpc.fderiv (𝕜 := ℝ))
  set Mp := max Mp₀ 0
  have hMp : 0 ≤ Mp := le_max_right _ _
  have hMpb : ∀ y, ‖fderiv ℝ p y‖ ≤ Mp := fun y => (hMp₀ y).trans (le_max_left _ _)
  -- the boundary curve is `c₀ t = p (u₀ (ccwLoop 1 t))`
  have hloopmem : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall, dist_zero_right, bchm_norm_ccwLoop_one]
  have hc₀p : ∀ t, c₀ t = p (u₀ (ccwLoop 1 t)) := by
    intro t
    rw [(hc₀.1 t).2, hpe _ (ball_subset_closedBall
      (ball_subset_ball hρ₁1.le (hc₀.1 t).1))]
  have hc₀cont : Continuous c₀ := by
    have : c₀ = fun t => p (u₀ (ccwLoop 1 t)) := funext hc₀p
    rw [this]
    exact hp.continuous.comp (hu₀s.continuousOn.comp_continuous bchm_ccwLoop_continuous hloopmem)
  have hc₀per : Function.Periodic c₀ 1 := by
    intro t; rw [hc₀p, hc₀p, bchm_ccwLoop_periodic t]
  have hcpt : IsCompact (Set.range c₀) := hc₀per.compact_of_continuous one_ne_zero hc₀cont
  obtain ⟨R', hR', hR'sub⟩ := exists_pos_lt_subset_ball one_pos hcpt.isClosed
    (by rintro _ ⟨t, rfl⟩; exact (hc₀.1 t).1)
  have hR'1 : R' < 1 := hR'.2
  set r := (1 - R') / (Mp + 1) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hMpr : Mp * r < 1 - R' := by
    have : (Mp + 1) * r = 1 - R' := by rw [hr]; field_simp
    nlinarith
  refine ⟨r, K₁ + Mp,
    fun q => u₀ q.1 + q.2 + (F (u₀ q.1 + q.2) - F (u₀ q.1) - fderiv ℝ F (u₀ q.1) q.2),
    fun t v => p (u₀ (ccwLoop 1 t) + v), hr0, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness of the chart
    have hA : ContDiffOn ℝ ∞ (fun q : ℂ × V 1 => u₀ q.1)
        (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) :=
      hu₀s.comp contDiffOn_fst (fun q hq => hq.1)
    have hB : ContDiffOn ℝ ∞ (fun q : ℂ × V 1 => q.2)
        (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) := contDiffOn_snd
    have hDF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) le_rfl
    exact (hA.add hB).add (((hF.comp_contDiffOn (hA.add hB)).sub (hF.comp_contDiffOn hA)).sub
      ((hDF'.comp_contDiffOn hA).clm_apply hB))
  · intro z _
    refine ⟨by simp, ?_⟩
    have hFz : HasFDerivAt F (fderiv ℝ F (u₀ z)) (u₀ z + 0) := by
      simpa using (hFd (u₀ z)).hasFDerivAt
    have hlin : HasFDerivAt (fun v : V 1 => u₀ z + v) (ContinuousLinearMap.id ℝ (V 1)) 0 :=
      (hasFDerivAt_id (0 : V 1)).const_add (u₀ z)
    have h := hlin.add (((hFz.comp (0 : V 1) hlin).sub_const (F (u₀ z))).sub
      (fderiv ℝ F (u₀ z)).hasFDerivAt)
    have hfd : fderiv ℝ (fun v : V 1 => u₀ z + v +
        (F (u₀ z + v) - F (u₀ z) - fderiv ℝ F (u₀ z) v)) 0 =
        ContinuousLinearMap.id ℝ (V 1) + ((fderiv ℝ F (u₀ z)).comp
          (ContinuousLinearMap.id ℝ (V 1)) - fderiv ℝ F (u₀ z)) := h.fderiv
    show fderiv ℝ (fun v : V 1 => u₀ z + v +
        (F (u₀ z + v) - F (u₀ z) - fderiv ℝ F (u₀ z) v)) 0 = _
    rw [hfd]
    ext w
    simp
  · exact hp.continuous.comp
      (((hu₀s.continuousOn.comp_continuous bchm_ccwLoop_continuous hloopmem).comp
        continuous_fst).add continuous_snd)
  · intro t v
    rw [hc₀p t]
    have := bchm_lip hpd hMpb (u₀ (ccwLoop 1 t) + v) (u₀ (ccwLoop 1 t))
    simp only [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rintro t _ ⟨w, rfl⟩ hv
    have hct : c₀ t ∈ ball (0 : ℂ) ρ₁ := ball_subset_ball hρ₁1.le (hc₀.1 t).1
    have hy : u₀ (ccwLoop 1 t) = e (c₀ t) := (hc₀.1 t).2
    refine ⟨?_, ?_⟩
    · have hlip := bchm_lip hpd hMpb (u₀ (ccwLoop 1 t) + fderiv ℝ e (c₀ t) w) (u₀ (ccwLoop 1 t))
      simp only [add_sub_cancel_left] at hlip
      rw [← hc₀p t] at hlip
      have hc : ‖c₀ t‖ < R' := by
        have := hR'sub ⟨t, rfl⟩; simpa using this
      rw [mem_ball, dist_zero_right]
      calc ‖p (u₀ (ccwLoop 1 t) + fderiv ℝ e (c₀ t) w)‖
          ≤ ‖c₀ t‖ + ‖p (u₀ (ccwLoop 1 t) + fderiv ℝ e (c₀ t) w) - c₀ t‖ := by
            have := norm_add_le (c₀ t) (p (u₀ (ccwLoop 1 t) + fderiv ℝ e (c₀ t) w) - c₀ t)
            simpa using this
        _ < 1 := by
            have : Mp * ‖fderiv ℝ e (c₀ t) w‖ ≤ Mp * r :=
              mul_le_mul_of_nonneg_left hv.le hMp
            linarith
    · show u₀ (ccwLoop 1 t) + fderiv ℝ e (c₀ t) w +
          (F (u₀ (ccwLoop 1 t) + fderiv ℝ e (c₀ t) w) - F (u₀ (ccwLoop 1 t)) -
            fderiv ℝ F (u₀ (ccwLoop 1 t)) (fderiv ℝ e (c₀ t) w)) =
          e (p (u₀ (ccwLoop 1 t) + fderiv ℝ e (c₀ t) w))
      rw [hy, hDF _ hct w]
      simp only [hFdef, hpe _ (ball_subset_closedBall hct)]
      abel
  · intro ξ hξ _
    obtain ⟨hs, hb⟩ := hTAY ξ hξ
    refine ⟨hs, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hb z hz
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ (r K : ℝ) (Φ : ℂ × V 1 → V 1) (γ : ℝ → V 1 → ℂ), 0 < r ∧ 0 ≤ K ∧
      ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
        fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1)) ∧
      Continuous (fun q : ℝ × V 1 => γ q.1 q.2) ∧
      (∀ t v, ‖γ t v - c₀ t‖ ≤ K * ‖v‖) ∧
      (∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
        γ t v ∈ ball (0 : ℂ) 1 ∧ Φ (ccwLoop 1 t, v) = e (γ t v)) ∧
      ∀ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ < r) →
        ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖Φ (z, ξ z) - u₀ z‖ ≤ K * ‖ξ z‖ ∧
          ‖fderivWithin ℝ (fun w => Φ (w, ξ w)) (closedBall 0 1) z -
              fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤
            K * (‖ξ z‖ + ‖fderivWithin ℝ ξ (closedBall 0 1) z‖) :=
  exists_boundary_chart_of_isEmbeddedHoloDisk_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`. There is a smooth family of local
charts `v ↦ Φ (z, v)` around `u₀ z`, `z` in the closed unit disk and `v` in the ball of radius `r`, with
`Φ (z, 0) = u₀ z` and derivative in `v` at `0` the identity, that carries vectors tangent to the surface
`e` at the boundary into the surface: for `v` tangent to `e` at `c₀ t` and `‖v‖ < r`,
`Φ (e^{2πit}, v) = e (γ t v)` with `γ t v` in the open unit disk, where `γ` is continuous,
`γ t 0 = c₀ t` and `‖γ t v - c₀ t‖ ≤ K ‖v‖`. Moreover composing with a smooth field `ξ` with
`‖ξ‖ < r` gives a map smooth on the closed disk whose distance to `u₀` is at most `K ‖ξ‖` and whose
derivative (within the closed disk) differs from that of `u₀` by at most `K (‖ξ‖ + ‖Dξ‖)` pointwise. -/
theorem exists_boundary_chart_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ (r K : ℝ) (Φ : ℂ × V 1 → V 1) (γ : ℝ → V 1 → ℂ), 0 < r ∧ 0 ≤ K ∧
      ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
        fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1)) ∧
      Continuous (fun q : ℝ × V 1 => γ q.1 q.2) ∧
      (∀ t v, ‖γ t v - c₀ t‖ ≤ K * ‖v‖) ∧
      (∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
        γ t v ∈ ball (0 : ℂ) 1 ∧ Φ (ccwLoop 1 t, v) = e (γ t v)) ∧
      ∀ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ < r) →
        ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖Φ (z, ξ z) - u₀ z‖ ≤ K * ‖ξ z‖ ∧
          ‖fderivWithin ℝ (fun w => Φ (w, ξ w)) (closedBall 0 1) z -
              fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤
            K * (‖ξ z‖ + ‖fderivWithin ℝ ξ (closedBall 0 1) z‖) := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
