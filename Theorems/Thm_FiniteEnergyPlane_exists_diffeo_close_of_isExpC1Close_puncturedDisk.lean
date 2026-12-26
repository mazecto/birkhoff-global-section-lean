import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_diffeo_affine_near_finset
import Theorems.Thm_FiniteEnergyPlane_exists_norm_sub_le_of_symplCoord_close
import Theorems.Thm_FiniteEnergyPlane_exists_weight_mul_norm_fderiv_symplCoord_le
import Theorems.Thm_FiniteEnergyPlane_exists_shift_near_one_of_isExpC1Close

section




namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

private theorem secS_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 < f i) :
    ∃ ε > 0, ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ε (f a), lt_min hε (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs i hi)

/-- uniform separation of the punctures -/
private theorem secS_geom (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ D > 0, D ≤ 1 / 4 ∧ (∀ w ∈ Γ₀, ∀ x, ‖x - w‖ ≤ 4 * D → ‖x‖ < 1) ∧
      ∀ w ∈ Γ₀, ∀ w' ∈ Γ₀, w ≠ w' → 8 * D ≤ dist w w' := by
  classical
  obtain ⟨a, ha, h1⟩ := secS_pos Γ₀ (fun w => 1 - ‖w‖) fun w hw => by
    have := mem_ball_zero_iff.1 (hΓ₀ hw); linarith
  obtain ⟨b, hb, h2⟩ := secS_pos Γ₀.offDiag (fun p => dist p.1 p.2) fun p hp =>
    dist_pos.2 (Finset.mem_offDiag.1 hp).2.2
  refine ⟨min (1 / 4) (min (a / 8) (b / 8)), by positivity, min_le_left _ _, fun w hw x hx => ?_,
    fun w hw w' hw' hne => ?_⟩
  · have h3 : min (1 / 4) (min (a / 8) (b / 8)) ≤ a / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 := h1 w hw
    have h5 : ‖x‖ ≤ ‖x - w‖ + ‖w‖ := by simpa using norm_add_le (x - w) w
    linarith
  · have h3 : min (1 / 4) (min (a / 8) (b / 8)) ≤ b / 8 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h4 := h2 (w, w') (Finset.mem_offDiag.2 ⟨hw, hw', hne⟩)
    simp only at h4; linarith

private theorem secS_contDiffAt (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {y : V 1} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (symplCoord H) y :=
  (contDiffAt_aCoord_proj H hH y hy).1.prodMk (contDiffAt_aCoord_proj H hH y hy).2

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

private theorem secW_upper {Γ₀ : Finset ℂ} (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {w : ℂ} (hw : w ∈ Γ₀) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) : cylWeight Γ₀ x ≤ 2 ^ Γ₀.card * ‖x - w‖ := by
  classical
  unfold cylWeight
  rw [← Finset.mul_prod_erase Γ₀ _ hw, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ∏ v ∈ Γ₀.erase w, ‖x - v‖ ≤ ∏ _v ∈ Γ₀.erase w, (2 : ℝ) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun v hv => by
      have h2 := mem_ball_zero_iff.1 (hΓ₀ (Finset.mem_of_mem_erase hv))
      have h3 := mem_ball_zero_iff.1 hx
      exact (norm_sub_le _ _).trans (by linarith)
  rw [Finset.prod_const] at h1
  exact h1.trans (pow_le_pow_right₀ one_le_two (Finset.card_erase_le))

private theorem secW_upper' {Γ₀ : Finset ℂ} (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) : cylWeight Γ₀ x ≤ 2 ^ Γ₀.card := by
  unfold cylWeight
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun v hv => ?_
  have h2 := mem_ball_zero_iff.1 (hΓ₀ hv)
  have h3 := mem_ball_zero_iff.1 hx
  exact (norm_sub_le _ _).trans (by linarith)

private theorem secW_lower {Γ₀ : Finset ℂ} {s : ℝ} (hs : 0 ≤ s) {x : ℂ}
    (hx : ∀ v ∈ Γ₀, s ≤ ‖x - v‖) : s ^ Γ₀.card ≤ cylWeight Γ₀ x := by
  unfold cylWeight
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => hs) hx

private theorem secW_lower' {Γ₀ : Finset ℂ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {w : ℂ} (hw : w ∈ Γ₀) {x : ℂ}
    (hx : ∀ v ∈ Γ₀, v ≠ w → s ≤ ‖x - v‖) : ‖x - w‖ * s ^ Γ₀.card ≤ cylWeight Γ₀ x := by
  classical
  unfold cylWeight
  rw [← Finset.mul_prod_erase Γ₀ _ hw]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : ∏ _v ∈ Γ₀.erase w, s ≤ ∏ v ∈ Γ₀.erase w, ‖x - v‖ :=
    Finset.prod_le_prod (fun _ _ => hs.le) fun v hv =>
      hx v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  rw [Finset.prod_const] at h1
  exact (pow_le_pow_of_le_one hs.le hs1 (Finset.card_erase_le)).trans h1

set_option maxHeartbeats 1600000 in
private theorem exists_diffeo_close_of_isExpC1Close_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₁ < (1 : ℝ), ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u →
        IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧ ψ '' (Γ₀ : Set ℂ) = Γ ∧
          (∀ z : ℂ, r₁ ≤ ‖z‖ → ψ z = z) ∧
          (∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
            ‖u (ψ z) - u₀ z‖ ≤ κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
            cylWeight Γ₀ z * ‖fderiv ℝ (fun x => u (ψ x)) z - fderiv ℝ u₀ z‖ ≤
              κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ := by
  classical
  obtain ⟨rs, hrs, hshift⟩ :=
    exists_shift_near_one_of_isExpC1Close H hH e ρ z₀ J δ hcomp p₀ Γ₀ u₀ hu₀ hemb₀ hend₀
  obtain ⟨B₀, hB₀⟩ := exists_weight_mul_norm_fderiv_symplCoord_le H hH (J p₀) (hcomp p₀ hp₀) e z₀ _
    Γ₀ u₀ hu₀ hend₀
  obtain ⟨C, hC, hSC⟩ := exists_norm_sub_le_of_symplCoord_close H hH
  obtain ⟨hΓ₀, hs₀, hne₀, -, -, -⟩ := hu₀
  obtain ⟨D, hD, hD4, hball, hsep⟩ := secS_geom Γ₀ hΓ₀
  obtain ⟨a, ha, hal⟩ := secS_pos Γ₀ (fun w => 1 - ‖w‖) fun w hw => by
    have := mem_ball_zero_iff.1 (hΓ₀ hw); linarith
  refine ⟨1 - a / 2, by linarith, fun α hα => ?_⟩
  set β := α / (2 * π) with hβ
  have hβ0 : 0 < β := by rw [hβ]; positivity
  refine ⟨min rs (min (D / 2) (a / 4)), by positivity, β, hβ0, fun r hr hrr κ hκ => ?_⟩
  have hrs' : r ≤ rs := hrr.trans (min_le_left _ _)
  have hrD : r ≤ D / 2 := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hra : r ≤ a / 4 := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  set n := Γ₀.card with hn
  set T : ℝ := 2 ^ n with hT
  have hT1 : 1 ≤ T := one_le_pow₀ one_le_two
  have hT0 : 0 < T := by linarith
  set B : ℝ := max B₀ 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  -- the base curve in symplectization coordinates
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hcl : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ closedBall 0 1 \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  set F₀ : ℂ → ℝ × V 1 := fun y => symplCoord H (u₀ y) with hF₀
  have hF₀s : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ContDiffAt ℝ ∞ F₀ x := fun x hx =>
    (secS_contDiffAt H hH (hne₀ x (hcl hx))).comp x ((hs₀.mono hcl).contDiffAt (hO.mem_nhds hx))
  have hF₀b : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ x * ‖fderiv ℝ F₀ x‖ ≤ B :=
    fun x hx => (hB₀ x hx).trans (le_max_left _ _)
  have hwpos : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), 0 < cylWeight Γ₀ x := fun x hx =>
    Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun h => hx.2 (h ▸ hw))
  -- constants
  set m₀ : ℝ := (5 * r / 4) ^ n with hm₀
  have hm₀0 : 0 < m₀ := by rw [hm₀]; positivity
  have hm₀1 : m₀ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  set m₁ : ℝ := m₀ ^ β with hm₁
  have hm₁0 : 0 < m₁ := Real.rpow_pos_of_pos hm₀0 _
  have hm₁1 : m₁ ≤ 1 := Real.rpow_le_one hm₀0.le hm₀1 hβ0.le
  set c₁ : ℝ := (2 / D ^ n) ^ β with hc₁
  have hc₁0 : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  set M₀ : ℝ := C * (T * (B / m₀ + 4) + 2 * B + 2) with hM₀
  set M₁ : ℝ := C * c₁ * (T + B + 1) with hM₁
  set M₂ : ℝ := c₁ * T ^ β with hM₂
  have hM₀0 : 0 < M₀ := by rw [hM₀]; positivity
  have hM₁0 : 0 < M₁ := by rw [hM₁]; positivity
  have hM₂0 : 0 < M₂ := by rw [hM₂]; positivity
  set G : ℝ := 1 + M₀ + M₁ + 2 * M₂ with hG
  have hG0 : 0 < G := by rw [hG]; positivity
  set t : ℝ := min (min (1 / 4) (r / 8)) (min κ (min (κ * m₁ / G) (1 / G))) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht4 : t ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have htr : t ≤ r / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have htκ : t ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have htG : t * G ≤ κ * m₁ := by
    have : t ≤ κ * m₁ / G :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hG0] at this
  have htG' : t * G ≤ 1 := by
    have : t ≤ 1 / G := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hG0] at this
  have ht_M₀ : t * M₀ ≤ κ * m₁ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ht0.le) htG
    rw [hG]; linarith
  have ht_M₁ : t * M₁ ≤ κ := by
    refine (le_trans (mul_le_mul_of_nonneg_left ?_ ht0.le) htG).trans (mul_le_of_le_one_right hκ.le hm₁1)
    rw [hG]; linarith
  have ht_M₂ : t * M₂ ≤ 1 / 2 := by
    have : t * (2 * M₂) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ht0.le) htG'
      rw [hG]; linarith
    linarith
  -- uniform continuity on the transition region
  set N : Set ℂ := (⋂ v ∈ Γ₀, {x | 5 * r / 4 ≤ ‖x - v‖}) ∩ ⋃ w ∈ Γ₀, closedBall w (7 * r / 4) with hN
  have hNc : IsCompact N := (Γ₀.isCompact_biUnion fun w _ => isCompact_closedBall _ _).inter_left
    (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
  have hNO : N ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    rintro x ⟨h1, h2⟩
    obtain ⟨w, hw, h3⟩ := mem_iUnion₂.1 h2
    rw [mem_closedBall, dist_eq_norm] at h3
    refine ⟨mem_ball_zero_iff.2 (hball w hw x (by linarith)), fun hx => ?_⟩
    have := mem_iInter₂.1 h1 x hx
    simp only [mem_setOf_eq, sub_self, norm_zero] at this; linarith
  obtain ⟨τ, hτ, hunif⟩ : ∃ τ > 0, ∀ x ∈ N, ∀ y, dist x y < τ →
      dist (F₀ y) (F₀ x) ≤ t ∧ ‖fderiv ℝ F₀ y - fderiv ℝ F₀ x‖ ≤ t := by
    have h1 := hNc.uniformContinuousAt_of_continuousAt F₀
      (fun x hx => (hF₀s x (hNO hx)).continuousAt) (Metric.dist_mem_uniformity ht0)
    have h2 := hNc.uniformContinuousAt_of_continuousAt (fderiv ℝ F₀)
      (fun x hx => ((hF₀s x (hNO hx)).fderiv_right (m := 0) (by simp)).continuousAt)
      (Metric.dist_mem_uniformity ht0)
    obtain ⟨τ₁, hτ₁, h1⟩ := Metric.mem_uniformity_dist.1 h1
    obtain ⟨τ₂, hτ₂, h2⟩ := Metric.mem_uniformity_dist.1 h2
    refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun x hx y hxy => ⟨?_, ?_⟩⟩
    · have h3 : dist (F₀ x) (F₀ y) < t := h1 (hxy.trans_le (min_le_left _ _)) hx
      rw [dist_comm]; exact h3.le
    · have h3 : dist (fderiv ℝ F₀ x) (fderiv ℝ F₀ y) < t := h2 (hxy.trans_le (min_le_right _ _)) hx
      rw [← dist_eq_norm, dist_comm]; exact h3.le
  obtain ⟨μd, hμd, hdiff⟩ := exists_diffeo_affine_near_finset Γ₀ r hr
    (fun w hw w' hw' hne => by have := hsep w hw w' hw' hne; linarith) (min t (τ / 2)) (by positivity)
  set μ : ℝ := min t (μd / 2) with hμ
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμt : μ ≤ t := min_le_left _ _
  have hμd' : μ ≤ μd / 2 := min_le_right _ _
  obtain ⟨ε, hε, hshift⟩ := hshift r hr hrs' α hα μ hμ0
  refine ⟨ε, hε, fun p hp Γ u hu hclose => ?_⟩
  obtain ⟨σ, hσ, hmid, hends⟩ := hshift p hp Γ u hu hclose
  obtain ⟨hΓ, hs, hne, -, -, -⟩ := hu
  choose l hl1 hl2 using hends
  set zf : ℂ → ℂ := fun w => if h : w ∈ Γ₀ then (σ.symm ⟨w, h⟩ : ℂ) else w with hzf
  set lf : ℂ → ℂ := fun w => if h : w ∈ Γ₀ then l (σ.symm ⟨w, h⟩) else 1 with hlf
  have hzfΓ : ∀ w ∈ Γ₀, zf w ∈ Γ := fun w hw => by
    simp only [hzf, dif_pos hw]; exact (σ.symm ⟨w, hw⟩).2
  have hzfd : ∀ w ∈ Γ₀, ‖zf w - w‖ < μ := fun w hw => by
    have := hσ (σ.symm ⟨w, hw⟩)
    rw [Equiv.apply_symm_apply, dist_eq_norm] at this
    simp only [hzf, dif_pos hw]; exact this
  have hlf1 : ∀ w ∈ Γ₀, ‖lf w - 1‖ < μ := fun w hw => by
    simp only [hlf, dif_pos hw]; exact hl1 _
  have hendsf : ∀ w ∈ Γ₀, ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 2 * r →
      dist (symplCoord H (u (zf w + ζ))) (F₀ (w + lf w * ζ)) ≤ μ * ‖ζ‖ ^ β ∧
      ‖ζ‖ * ‖fderiv ℝ (fun x => symplCoord H (u (zf w + x))) ζ -
        fderiv ℝ (fun x => F₀ (w + lf w * x)) ζ‖ ≤ μ * ‖ζ‖ ^ β := fun w hw ζ h1 h2 => by
    have := hl2 (σ.symm ⟨w, hw⟩) ζ h1 h2
    rw [Equiv.apply_symm_apply] at this
    simp only [hzf, hlf, dif_pos hw]; exact this
  have hlfn : ∀ w ∈ Γ₀, 3 / 4 ≤ ‖lf w‖ := fun w hw => by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - lf w)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at h1
    linarith [hlf1 w hw]
  have hlf0 : ∀ w ∈ Γ₀, lf w ≠ 0 := fun w hw => norm_pos_iff.1 (by linarith [hlfn w hw])
  have hlinv : ∀ w ∈ Γ₀, ‖(lf w)⁻¹‖ ≤ 4 / 3 := fun w hw => by
    rw [norm_inv]
    have := inv_anti₀ (by norm_num) (hlfn w hw)
    norm_num at this; exact this
  obtain ⟨ψ, hψs, hψb, hψ1, hψ2, hψ3⟩ := hdiff zf (fun w => (lf w)⁻¹) fun w hw => by
    refine ⟨(hzfd w hw).le.trans (by linarith), ?_⟩
    have e1 : (lf w)⁻¹ - 1 = (lf w)⁻¹ * (1 - lf w) := by
      rw [mul_sub, inv_mul_cancel₀ (hlf0 w hw), mul_one]
    rw [e1, norm_mul, norm_sub_rev]
    have := mul_le_mul (hlinv w hw) (hlf1 w hw).le (norm_nonneg _) (by norm_num)
    linarith
  have hψw : ∀ w ∈ Γ₀, ψ w = zf w := fun w hw => by
    rw [hψ1 w hw w (by rw [sub_self, norm_zero]; positivity)]; simp
  have himg : ψ '' (Γ₀ : Set ℂ) = Γ := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩; rw [hψw w hw]; exact hzfΓ w hw
    · intro hy
      refine ⟨σ ⟨y, hy⟩, (σ ⟨y, hy⟩).2, ?_⟩
      rw [hψw _ (σ ⟨y, hy⟩).2]
      simp only [hzf, dif_pos (σ ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hψ0 : ∀ x, ‖ψ x - x‖ ≤ min t (τ / 2) := fun x => by
    have := hψ3 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero] at this
  have hψd : ∀ x, ‖fderiv ℝ ψ x - ContinuousLinearMap.id ℝ ℂ‖ ≤ t := fun x => by
    have h1 := (hψ3 1 (by norm_num) x).trans (min_le_left _ _)
    rw [norm_iteratedFDeriv_one] at h1
    have h2 : fderiv ℝ (fun x => ψ x - x) x = fderiv ℝ ψ x - ContinuousLinearMap.id ℝ ℂ :=
      (((hψs.differentiable (by simp)) x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
    rwa [h2] at h1
  have hψt : ∀ x, ‖ψ x - x‖ ≤ t := fun x => (hψ0 x).trans (min_le_left _ _)
  have hψball : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ψ x ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) := by
    intro x hx
    refine ⟨?_, fun h => ?_⟩
    · by_cases h : ∀ w ∈ Γ₀, 7 * r / 4 ≤ ‖x - w‖
      · rw [hψ2 x h]; exact hx.1
      · push_neg at h
        obtain ⟨w, hw, h1⟩ := h
        refine mem_ball_zero_iff.2 (hball w hw _ ?_)
        have e1 : ψ x - w = (ψ x - x) + (x - w) := by ring
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        linarith [hψt x]
    · rw [← himg] at h
      obtain ⟨w, hw, h1⟩ := h
      exact hx.2 (hψb.1 h1 ▸ hw)
  have hOΓ : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) := isOpen_ball.sdiff Γ.finite_toSet.isClosed
  have hclΓ : ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆ closedBall 0 1 \ (Γ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  set F : ℂ → ℝ × V 1 := fun y => symplCoord H (u y) with hF
  have hFs : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ContDiffAt ℝ ∞ F x := fun x hx =>
    (secS_contDiffAt H hH (hne x (hclΓ hx))).comp x ((hs.mono hclΓ).contDiffAt (hOΓ.mem_nhds hx))
  refine ⟨ψ, hψs, hψb, himg, fun z hz => ?_, fun k hk z => (hψ3 k hk z).trans
    ((min_le_left _ _).trans htκ), fun x hx => ?_⟩
  · refine hψ2 z fun w hw => ?_
    have h1 := hal w hw
    have h2 := norm_sub_norm_le z w
    linarith
  have hy := hψball x hx
  have hwx := hwpos x hx
  set wx := cylWeight Γ₀ x with hwdef
  have hwxT : wx ≤ T := secW_upper' hΓ₀ hx.1
  have hwxβ : 0 < wx ^ β := Real.rpow_pos_of_pos hwx _
  have hux : u (ψ x) ≠ 0 := hne _ (hclΓ hy)
  have hu₀x : u₀ x ≠ 0 := hne₀ _ (hcl hx)
  have hFψ : HasFDerivAt (fun y => symplCoord H (u (ψ y))) ((fderiv ℝ F (ψ x)).comp (fderiv ℝ ψ x)) x :=
    (((hFs _ hy).differentiableAt (by simp)).hasFDerivAt).comp x
      ((hψs.differentiable (by simp)) x).hasFDerivAt
  have hF₀d := (hF₀s x hx).differentiableAt (by simp)
  have hBx : wx * ‖fderiv ℝ F₀ x‖ ≤ B := hF₀b x hx
  -- the final estimate from bounds in symplectization coordinates
  have hfinal : ∀ η η' : ℝ, 0 ≤ η → η ≤ 1 / 2 → dist (F (ψ x)) (F₀ x) ≤ η →
      ‖fderiv ℝ (fun y => symplCoord H (u (ψ y))) x - fderiv ℝ F₀ x‖ ≤ η' →
      C * η ≤ κ * wx ^ β → C * (wx * η' + B * η) ≤ κ * wx ^ β →
      ‖u (ψ x) - u₀ x‖ ≤ κ * wx ^ β * ‖u₀ x‖ ∧
        wx * ‖fderiv ℝ (fun x => u (ψ x)) x - fderiv ℝ u₀ x‖ ≤ κ * wx ^ β * ‖u₀ x‖ := by
    intro η η' hη0 hη h1 h2 h3 h4
    obtain ⟨h5, h6⟩ := hSC (fun y => u (ψ y)) u₀ x η η' _ hux hu₀x hFψ.differentiableAt hF₀d hη h1 h2
      le_rfl
    refine ⟨h5.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)), ?_⟩
    calc _ ≤ wx * (C * (η' + ‖fderiv ℝ F₀ x‖ * η) * ‖u₀ x‖) := mul_le_mul_of_nonneg_left h6 hwx.le
      _ = C * (wx * η' + wx * ‖fderiv ℝ F₀ x‖ * η) * ‖u₀ x‖ := by ring
      _ ≤ C * (wx * η' + B * η) * ‖u₀ x‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (norm_nonneg _)
          linarith [mul_le_mul_of_nonneg_right hBx hη0]
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  by_cases hnear : ∃ w ∈ Γ₀, ‖x - w‖ < 5 * r / 4
  · -- near a puncture
    obtain ⟨w, hw, hxw⟩ := hnear
    have hxw0 : 0 < ‖x - w‖ := by
      rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact hx.2 hw
    set ζ : ℂ := (lf w)⁻¹ * (x - w) with hζ
    have hζn : ‖ζ‖ = ‖(lf w)⁻¹‖ * ‖x - w‖ := norm_mul _ _
    have hζ0 : ζ ≠ 0 := mul_ne_zero (inv_ne_zero (hlf0 w hw)) (norm_pos_iff.1 hxw0)
    have hζp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hζle : ‖ζ‖ ≤ 4 / 3 * ‖x - w‖ := by
      rw [hζn]; exact mul_le_mul_of_nonneg_right (hlinv w hw) hxw0.le
    have hlζ : w + lf w * ζ = x := by
      rw [hζ, mul_inv_cancel_left₀ (hlf0 w hw)]; ring
    have hψx : ψ x = zf w + ζ := hψ1 w hw x hxw.le
    obtain ⟨h1, h2⟩ := hendsf w hw ζ hζ0 (by linarith)
    rw [hlζ] at h1
    -- the powers
    have hpow : ‖ζ‖ ^ β ≤ c₁ * wx ^ β := by
      have h3 : ‖x - w‖ * D ^ n ≤ wx := secW_lower' hD (by linarith) hw fun v hv hvw => by
        have h4 := hsep w hw v hv (Ne.symm hvw)
        have h5 : ‖w - v‖ ≤ ‖x - w‖ + ‖x - v‖ := by
          rw [show w - v = (x - v) - (x - w) by ring, add_comm]; exact norm_sub_le _ _
        rw [dist_eq_norm] at h4; linarith
      have h4 : ‖ζ‖ ≤ 2 / D ^ n * wx := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h5 := mul_le_mul_of_nonneg_right hζle (by positivity : 0 ≤ D ^ n)
        linarith
      rw [hc₁, ← Real.mul_rpow (by positivity) hwx.le]
      exact Real.rpow_le_rpow (norm_nonneg _) h4 hβ0.le
    have hη : μ * ‖ζ‖ ^ β ≤ t * c₁ * wx ^ β := by
      have := mul_le_mul hμt hpow (by positivity) ht0.le
      linarith
    -- derivatives
    have hdd : ‖fderiv ℝ (fun y => symplCoord H (u (ψ y))) x - fderiv ℝ F₀ x‖ ≤
        t * c₁ * wx ^ β / ‖x - w‖ := by
      have hA : HasFDerivAt (fun y : ℂ => (lf w)⁻¹ * (y - w))
          ((lf w)⁻¹ • ContinuousLinearMap.id ℝ ℂ) x := by
        exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const w).const_mul ((lf w)⁻¹)
      have hg : DifferentiableAt ℝ (fun y => symplCoord H (u (zf w + y))) ζ := by
        have h3 := hFs _ hy
        rw [hψx] at h3
        exact (ContDiffAt.comp (g := F) (f := fun y => zf w + y) ζ h3
          (contDiffAt_const.add contDiffAt_id)).differentiableAt (by simp)
      have hh : DifferentiableAt ℝ (fun y => F₀ (w + lf w * y)) ζ := by
        have h3 := hF₀s x hx
        rw [← hlζ] at h3
        exact (ContDiffAt.comp (g := F₀) (f := fun y => w + lf w * y) ζ h3
          (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).differentiableAt (by simp)
      have e1 := (HasFDerivAt.comp (g := fun y => symplCoord H (u (zf w + y)))
        (f := fun y : ℂ => (lf w)⁻¹ * (y - w)) x hg.hasFDerivAt hA).fderiv
      have e2 := (HasFDerivAt.comp (g := fun y => F₀ (w + lf w * y))
        (f := fun y : ℂ => (lf w)⁻¹ * (y - w)) x hh.hasFDerivAt hA).fderiv
      have e3 : (fun y => symplCoord H (u (ψ y))) =ᶠ[𝓝 x]
          (fun y => symplCoord H (u (zf w + y))) ∘ fun y : ℂ => (lf w)⁻¹ * (y - w) := by
        have h3 : ∀ᶠ y in 𝓝 x, ‖y - w‖ < 5 * r / 4 :=
          (by fun_prop : Continuous fun y : ℂ => ‖y - w‖).continuousAt.eventually_lt
            continuousAt_const hxw
        filter_upwards [h3] with y hy
        simp only [Function.comp_apply]; rw [hψ1 w hw y hy.le]
      have e4 : F₀ = (fun y => F₀ (w + lf w * y)) ∘ fun y : ℂ => (lf w)⁻¹ * (y - w) := by
        funext y; simp only [Function.comp_apply]
        rw [mul_inv_cancel_left₀ (hlf0 w hw)]; congr 1; ring
      rw [e3.fderiv_eq, e1]
      conv_lhs => rw [e4]
      rw [e2, ← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h3 : ‖(lf w)⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ ≤ ‖(lf w)⁻¹‖ := by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
      refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans ?_
      rw [le_div_iff₀ hxw0, mul_assoc, ← hζn, mul_comm]
      exact h2.trans hη
    have hηT : t * c₁ * wx ^ β ≤ 1 / 2 := by
      have h3 : wx ^ β ≤ T ^ β := Real.rpow_le_rpow hwx.le hwxT hβ0.le
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ t * c₁)
      have h5 : t * c₁ * T ^ β = t * M₂ := by rw [hM₂]; ring
      linarith
    have hdist : dist (F (ψ x)) (F₀ x) ≤ t * c₁ * wx ^ β := by
      rw [hψx]; exact h1.trans hη
    have hM₁e : C * (T * (t * c₁ * wx ^ β) + B * (t * c₁ * wx ^ β)) + C * (t * c₁ * wx ^ β) =
        t * M₁ * wx ^ β := by rw [hM₁]; ring
    have hM₁' := mul_le_mul_of_nonneg_right ht_M₁ hwxβ.le
    have hp1 : 0 ≤ C * (t * c₁ * wx ^ β) := by positivity
    have hp2 : 0 ≤ C * (T * (t * c₁ * wx ^ β) + B * (t * c₁ * wx ^ β)) := by positivity
    refine hfinal _ _ (by positivity) hηT hdist hdd (by linarith) ?_
    have h3 : wx * (t * c₁ * wx ^ β / ‖x - w‖) ≤ T * (t * c₁ * wx ^ β) := by
      have h4 : wx ≤ T * ‖x - w‖ := secW_upper hΓ₀ hw hx.1
      rw [mul_div_assoc', div_le_iff₀ hxw0]
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ t * c₁ * wx ^ β)
      linarith
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h3 (B * (t * c₁ * wx ^ β))) hC.le
    linarith
  · -- away from the punctures
    push_neg at hnear
    have hwxm : m₀ ≤ wx := secW_lower (by positivity) hnear
    have hwxm₁ : m₁ ≤ wx ^ β := Real.rpow_le_rpow hm₀0.le hwxm hβ0.le
    set y := ψ x with hydef
    have hyc : dist (F₀ y) (F₀ x) ≤ t ∧ ‖fderiv ℝ F₀ y - fderiv ℝ F₀ x‖ ≤ t := by
      by_cases h : ∀ w ∈ Γ₀, 7 * r / 4 ≤ ‖x - w‖
      · rw [hydef, hψ2 x h, dist_self, sub_self, norm_zero]; exact ⟨ht0.le, ht0.le⟩
      · push_neg at h
        obtain ⟨w, hw, h1⟩ := h
        refine hunif x ⟨mem_iInter₂.2 hnear, mem_iUnion₂.2 ⟨w, hw, ?_⟩⟩ y ?_
        · rw [mem_closedBall, dist_eq_norm]; exact h1.le
        · rw [dist_comm, dist_eq_norm]
          exact ((hψ0 x).trans (min_le_right _ _)).trans_lt (by linarith)
    have hyfar : ∀ v ∈ Γ ∪ Γ₀, r ≤ dist y v := by
      have h1 : ∀ v ∈ Γ₀, 9 * r / 8 ≤ dist y v := fun v hv => by
        have h2 := hnear v hv
        have h3 : ‖x - v‖ ≤ ‖y - v‖ + ‖y - x‖ := by
          rw [show x - v = (y - v) - (y - x) by ring]; exact norm_sub_le _ _
        rw [dist_eq_norm]; linarith [hψt x]
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · have h2 := h1 _ (σ ⟨v, hv⟩).2
        have h3 := hσ ⟨v, hv⟩
        simp only at h3
        have h4 := dist_triangle y v (σ ⟨v, hv⟩ : ℂ)
        linarith
      · linarith [h1 v hv]
    obtain ⟨h1, h2⟩ := hmid y (ball_subset_closedBall hy.1) hyfar
    have hcb : closedBall (0 : ℂ) 1 ∈ 𝓝 y := mem_of_superset (isOpen_ball.mem_nhds hy.1)
      ball_subset_closedBall
    rw [fderivWithin_of_mem_nhds hcb, fderivWithin_of_mem_nhds hcb] at h2
    have hdist : dist (F y) (F₀ x) ≤ 2 * t := by
      have := dist_triangle (F y) (F₀ y) (F₀ x)
      have h3 : dist (F y) (F₀ y) < μ := h1
      linarith [hyc.1]
    have hF₀x : ‖fderiv ℝ F₀ x‖ ≤ B / m₀ := by
      rw [le_div_iff₀ hm₀0]
      have := mul_le_mul_of_nonneg_left hwxm (norm_nonneg (fderiv ℝ F₀ x))
      linarith
    have hBm : 0 ≤ B / m₀ := by positivity
    have hdd : ‖fderiv ℝ (fun y => symplCoord H (u (ψ y))) x - fderiv ℝ F₀ x‖ ≤
        t * (B / m₀ + 4) := by
      rw [hFψ.fderiv]
      have e1 : (fderiv ℝ F y).comp (fderiv ℝ ψ x) - fderiv ℝ F₀ x =
          (fderiv ℝ F y - fderiv ℝ F₀ y) + (fderiv ℝ F₀ y - fderiv ℝ F₀ x) +
            (fderiv ℝ F y).comp (fderiv ℝ ψ x - ContinuousLinearMap.id ℝ ℂ) := by
        ext1 v; simp
      have h3 : ‖fderiv ℝ F y - fderiv ℝ F₀ y‖ ≤ t := h2.le.trans hμt
      have h4 : ‖fderiv ℝ F y‖ ≤ B / m₀ + 2 * t := by
        have e2 : fderiv ℝ F y = (fderiv ℝ F y - fderiv ℝ F₀ y) + (fderiv ℝ F₀ y - fderiv ℝ F₀ x) +
          fderiv ℝ F₀ x := by abel
        rw [e2]
        refine (norm_add_le _ _).trans ?_
        linarith [norm_add_le (fderiv ℝ F y - fderiv ℝ F₀ y) (fderiv ℝ F₀ y - fderiv ℝ F₀ x), hyc.2]
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have h5 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ F y)
        (fderiv ℝ ψ x - ContinuousLinearMap.id ℝ ℂ)).trans
        (mul_le_mul h4 (hψd x) (norm_nonneg _) (by positivity))
      have h6 := norm_add_le (fderiv ℝ F y - fderiv ℝ F₀ y) (fderiv ℝ F₀ y - fderiv ℝ F₀ x)
      have h7 : 2 * t * t ≤ t := by nlinarith
      linarith [hyc.2]
    have hM₀e : C * (T * (t * (B / m₀ + 4)) + B * (2 * t)) + C * (2 * t) = t * M₀ := by
      rw [hM₀]; ring
    have hκm : t * M₀ ≤ κ * wx ^ β := ht_M₀.trans (mul_le_mul_of_nonneg_left hwxm₁ hκ.le)
    have hp1 : 0 ≤ C * (2 * t) := by positivity
    have hp2 : 0 ≤ C * (T * (t * (B / m₀ + 4)) + B * (2 * t)) := by positivity
    refine hfinal (2 * t) (t * (B / m₀ + 4)) (by positivity) (by linarith) hdist hdd (by linarith) ?_
    have h3 := mul_le_mul_of_nonneg_right hwxT (by positivity : 0 ≤ t * (B / m₀ + 4))
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h3 (B * (2 * t))) hC.le
    linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₁ < (1 : ℝ), ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u →
        IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧ ψ '' (Γ₀ : Set ℂ) = Γ ∧
          (∀ z : ℂ, r₁ ≤ ‖z‖ → ψ z = z) ∧
          (∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
            ‖u (ψ z) - u₀ z‖ ≤ κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
            cylWeight Γ₀ z * ‖fderiv ℝ (fun x => u (ψ x)) z - fderiv ℝ u₀ z‖ ≤
              κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ :=
  exists_diffeo_close_of_isExpC1Close_puncturedDisk_aux H hH e ρ z₀ J δ hcomp p₀ hp₀ Γ₀ u₀ hu₀ hemb₀ hend₀

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Reparametrization of punctured disks close to a given one. Let `(p₀, Γ₀, u₀)` be an embedded punctured
`J̃`-holomorphic disk with negative nondegenerate ends and `w = cylWeight Γ₀`. There is `r₁ < 1`, for every
`α > 0` there are `r₀ > 0` and `β > 0`, and for `0 < r ≤ r₀` and `κ > 0` an `ε > 0`, such that for every disk
`(p, Γ, u)` with `IsExpC1Close H r α ε Γ u Γ₀ u₀` some diffeomorphism `ψ` of the plane takes `Γ₀` to `Γ`, is the
identity on `r₁ ≤ |z|`, is `κ`-close to the identity in `C³`, and on the open unit disk minus `Γ₀` satisfies
`‖u ∘ ψ - u₀‖ ≤ κ w ^ β ‖u₀‖` and `w ‖D(u ∘ ψ) - Du₀‖ ≤ κ w ^ β ‖u₀‖`. -/
theorem exists_diffeo_close_of_isExpC1Close_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₁ < (1 : ℝ), ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u →
        IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧ ψ '' (Γ₀ : Set ℂ) = Γ ∧
          (∀ z : ℂ, r₁ ≤ ‖z‖ → ψ z = z) ∧
          (∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
            ‖u (ψ z) - u₀ z‖ ≤ κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
            cylWeight Γ₀ z * ‖fderiv ℝ (fun x => u (ψ x)) z - fderiv ℝ u₀ z‖ ≤
              κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ := by
  first
  | exact _root_.solution H hH e ρ z₀ J δ hcomp p₀ hp₀ Γ₀ u₀ hu₀ hemb₀ hend₀
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
