import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.Thm_FlowCalculus_exists_continuous_bijective_complete_flow
import Theorems.Thm_FlowCalculus_contDiff_complete_solution_family
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FiniteEnergyPlane_exists_exitTime_of_leavesRadiateFrom
import Theorems.Thm_FiniteEnergyPlane_flow_add_apply
import Theorems.Thm_FiniteEnergyPlane_exists_leafExitMap
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family
import Theorems.Thm_FiniteEnergyPlane_exists_strictMono_lift_of_hasLoopWind_one

section




/-! Coordinates (exit point, exit time) along the characteristic leaves of a disk. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem exists_leafCoordinates_aux (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z))) :
    ∃ (E : ℂ → ℂ) (b : ℂ → ℝ), ContinuousOn E (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      ContinuousOn b (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → E z ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ b z) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, E z = z ∧ b z = 0) ∧
      (∀ B : ℝ, IsCompact {z | z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ z₀ ∧ b z ≤ B}) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1, p ≠ z₀ → ∀ q ∈ closedBall (0 : ℂ) 1, q ≠ z₀ →
        E p = E q → b q ≤ b p → ∃ σ : ℝ → ℂ, σ 0 = p ∧ σ (b p - b q) = q ∧
          ∀ τ ∈ Icc 0 (b p - b q), σ τ ∈ closedBall (0 : ℂ) 1 ∧
            HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 (b p - b q)) τ) ∧
      (∀ (σ : ℝ → ℂ) (s : ℝ), 0 ≤ s → σ 0 ≠ z₀ →
        (∀ τ ∈ Icc 0 s, σ τ ∈ closedBall (0 : ℂ) 1 ∧
          HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 s) τ) →
        σ s ≠ z₀ ∧ E (σ s) = E (σ 0) ∧ b (σ s) = b (σ 0) - s) ∧
      ∀ c : ℝ → ℂ, ContDiff ℝ 1 c → (∀ t, c t ∈ closedBall (0 : ℂ) 1) →
        (∀ t, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
        HasLoopWind (fun t => c t - z₀) 1 →
        ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
          ∀ t, E (c t) = ccwLoop 1 (θ t) := by
  -- the cut-off characteristic field and its flow
  let χ : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  set X : ℂ → ℂ := fun z => ((χ z : ℝ) : ℂ) * charField e z with hXdef
  have hVc := contDiff_charField e he
  have hX : ContDiff ℝ ∞ X := (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hVc
  have hXK : HasCompactSupport X := by
    have : HasCompactSupport (fun z => ((χ z : ℝ) : ℂ)) :=
      χ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    exact this.mul_right
  have hXV : ∀ z ∈ ball (0 : ℂ) 2, X z = charField e z := by
    intro z hz
    have : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [hXdef, this]
  have hXV' : ∀ z ∈ closedBall (0 : ℂ) 1, X z = charField e z := fun z hz =>
    hXV z (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) (by norm_num)))
  obtain ⟨ψ, hψc, -, hψ0, -, hψd'⟩ := FlowCalculus.exists_continuous_bijective_complete_flow
    (fun _ y => X y) (hX.comp contDiff_snd)
    ⟨tsupport X, hXK, fun _ y hy => image_eq_zero_of_notMem_tsupport hy⟩
  have hψd : ∀ t y, HasDerivAt (fun s => ψ s y) (X (ψ t y)) t := hψd'
  obtain ⟨b, hbc, hb⟩ := exists_exitTime_of_leavesRadiateFrom e he z₀ hz₀ hV hL hS X hX hXK hXV ψ
    hψc hψ0 hψd
  have hgrp : ∀ s r y, ψ s (ψ r y) = ψ (s + r) y := flow_add_apply X hX hXK ψ hψ0 hψd
  set D := closedBall (0 : ℂ) 1 \ {z₀} with hD
  have hsph : ∀ y ∈ D, ∀ s, ψ s y ∈ sphere (0 : ℂ) 1 → s = b y := by
    intro y hy s hs
    obtain ⟨-, hin, -, hout, -⟩ := hb y hy.1 hy.2
    rcases lt_trichotomy s (b y) with h | h | h
    · have := mem_ball_zero_iff.1 (hin s h); rw [mem_sphere_zero_iff_norm] at hs; linarith
    · exact h
    · exact absurd (sphere_subset_closedBall hs) (hout s h)
  have hle : ∀ y ∈ D, ∀ s ≤ b y, ψ s y ∈ D := by
    intro y hy s hs
    obtain ⟨-, hin, hon, -, -, hne⟩ := hb y hy.1 hy.2
    refine ⟨?_, hne s⟩
    rcases hs.lt_or_eq with h | h
    · exact ball_subset_closedBall (hin s h)
    · rw [h]; exact sphere_subset_closedBall hon
  set Ex : ℂ → ℂ := fun y => ψ (b y) y with hExdef
  have hbflow : ∀ y ∈ D, ∀ r, ψ r y ∈ D → b (ψ r y) = b y - r ∧ Ex (ψ r y) = Ex y := by
    intro y hy r hry
    have h1 : ψ (b y - r) (ψ r y) = ψ (b y) y := by rw [hgrp]; ring_nf
    have hb' : b (ψ r y) = b y - r :=
      (hsph _ hry _ (by rw [h1]; exact (hb y hy.1 hy.2).2.2.1)).symm
    exact ⟨hb', by simp only [hExdef, hb', h1]⟩
  have hz₀n : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  have hsD : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ D := fun z hz => ⟨sphere_subset_closedBall hz, fun h => by
      rw [mem_singleton_iff] at h; subst h; rw [mem_sphere_zero_iff_norm] at hz; linarith⟩
  have hsb : ∀ z ∈ sphere (0 : ℂ) 1, b z = 0 := fun z hz =>
    (hsph z (hsD z hz) 0 (by rw [hψ0]; exact hz)).symm
  have hEc : ContinuousOn Ex D := hψc.comp_continuousOn (hbc.prodMk continuousOn_id)
  have hEs : ∀ z ∈ D, Ex z ∈ sphere (0 : ℂ) 1 := fun z hz => (hb z hz.1 hz.2).2.2.1
  have hEid : ∀ z ∈ sphere (0 : ℂ) 1, Ex z = z := fun z hz => by
    simp only [hExdef, hsb z hz, hψ0]
  have hback : ∀ z, ψ (-b z) (Ex z) = z := fun z => by simp only [hExdef, hgrp, neg_add_cancel, hψ0]
  -- the curve joining two points of a leaf
  have hjoin : ∀ p ∈ closedBall (0 : ℂ) 1, p ≠ z₀ → ∀ q ∈ closedBall (0 : ℂ) 1, q ≠ z₀ →
        Ex p = Ex q → b q ≤ b p → ∃ σ : ℝ → ℂ, σ 0 = p ∧ σ (b p - b q) = q ∧
          ∀ τ ∈ Icc 0 (b p - b q), σ τ ∈ closedBall (0 : ℂ) 1 ∧
            HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 (b p - b q)) τ := by
    intro p hp hpz q hq hqz hE hbq
    refine ⟨fun s => ψ s p, hψ0 p, ?_, fun τ hτ => ?_⟩
    · have h1 : ψ (b p - b q) p = ψ (-b q) (Ex p) := by
        simp only [hExdef, hgrp]; ring_nf
      show ψ (b p - b q) p = q
      rw [h1, hE, hback]
    · have h1 : ψ τ p ∈ closedBall (0 : ℂ) 1 :=
        (hle p ⟨hp, hpz⟩ τ (by linarith [hτ.2, (hb q hq hqz).1])).1
      refine ⟨h1, ?_⟩
      show HasDerivWithinAt (fun s => ψ s p) (charField e (ψ τ p)) _ τ
      rw [← hXV' _ h1]
      exact (hψd τ p).hasDerivWithinAt
  refine ⟨Ex, b, hEc, hbc, fun z hz hzz => ⟨hEs z ⟨hz, hzz⟩, (hb z hz hzz).1⟩,
    fun z hz => ⟨hEid z hz, hsb z hz⟩, ?_, hjoin, ?_, ?_⟩
  · -- compact sublevels
    intro B
    have himg : {z | z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ z₀ ∧ b z ≤ B} =
        (fun p : ℝ × ℂ => ψ p.1 p.2) '' (Icc (-B) 0 ×ˢ sphere (0 : ℂ) 1) := by
      ext z
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(-b z, Ex z), ⟨⟨by linarith, by linarith [(hb z h1 h2).1]⟩, hEs z ⟨h1, h2⟩⟩, hback z⟩
      · rintro ⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩
        have hqD := hsD q hq
        have h1 := hle q hqD s (by rw [hsb q hq]; exact hs.2)
        have h2 := (hbflow q hqD s h1).1
        rw [hsb q hq] at h2
        exact ⟨h1.1, h1.2, by show b (ψ s q) ≤ B; rw [h2]; linarith [hs.1]⟩
    rw [himg]
    exact (isCompact_Icc.prod (isCompact_sphere _ _)).image hψc
  · -- integral curves
    intro σ s hs hσz hσ
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hXK hX (by simp)
    have hσX : ∀ τ ∈ Icc 0 s, HasDerivWithinAt σ (X (σ τ)) (Icc 0 s) τ := fun τ hτ => by
      rw [hXV' _ (hσ τ hτ).1]; exact (hσ τ hτ).2
    have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => X) (s := fun _ => univ) (K := K)
      (a := 0) (b := s) (f := fun r => ψ r (σ 0)) (g := σ) (fun t _ => hK.lipschitzOnWith)
      (fun t _ => (hψd t (σ 0)).continuousAt.continuousWithinAt)
      (fun t _ => (hψd t (σ 0)).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (fun τ hτ => (hσX τ hτ).continuousWithinAt)
      (fun t ht => (hσX t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      (fun _ _ => mem_univ _) (hψ0 _)
    have h1 : ψ s (σ 0) = σ s := heq ⟨hs, le_rfl⟩
    have h0D : σ 0 ∈ D := ⟨(hσ 0 ⟨le_rfl, hs⟩).1, hσz⟩
    have h1D : ψ s (σ 0) ∈ D := ⟨by rw [h1]; exact (hσ s ⟨hs, le_rfl⟩).1, (hb _ h0D.1 hσz).2.2.2.2.2 s⟩
    have h2 := hbflow _ h0D s h1D
    rw [h1] at h2 h1D
    exact ⟨h1D.2, h2.2, h2.1⟩
  · -- transverse loops
    intro c hc hcA htr hw
    have hcz : ∀ t, c t ≠ z₀ := fun t => sub_ne_zero.1 (hw.2.2.1 t)
    have hcD : ∀ t, c t ∈ D := fun t => ⟨hcA t, hcz t⟩
    have hcc : Continuous c := hc.continuous
    have hbcc : Continuous (fun t => b (c t)) := hbc.comp_continuous hcc hcD
    set γ : ℝ → ℂ := fun t => Ex (c t) with hγdef
    have hγc : Continuous γ := hEc.comp_continuous hcc hcD
    have hγ1 : ∀ t, ‖γ t‖ = 1 := fun t => mem_sphere_zero_iff_norm.1 (hEs _ (hcD t))
    have hcper : Function.Periodic c 1 := fun t => by
      have := hw.2.1 t; simpa using this
    have hγper : Function.Periodic γ 1 := fun t => by simp only [hγdef, hcper t]
    -- injectivity
    obtain ⟨E', -, -, hE'id, hE'leaf, hE'loop⟩ := exists_leafExitMap e he z₀ hz₀ hV hL hS
    have hEE : ∀ p ∈ D, E' p = Ex p := by
      intro p hp
      have hq := hEs p hp
      have hqD := hsD _ hq
      obtain ⟨σ, h1, h2, h3⟩ := hjoin p hp.1 hp.2 (Ex p) hqD.1 hqD.2 (hEid _ hq).symm
        (by rw [hsb _ hq]; exact (hb p hp.1 hp.2).1)
      have hbp : 0 ≤ b p - b (Ex p) := by rw [hsb _ hq]; linarith [(hb p hp.1 hp.2).1]
      rw [hE'leaf p (Ex p) hp.1 hp.2 ⟨σ, 0, b p - b (Ex p), h1, h2, by rw [uIcc_of_le hbp]; exact h3⟩,
        hE'id _ hq]
    have hinj : InjOn γ (Ico 0 1) := by
      have := (hE'loop c hc hcA hcz htr).2 hw
      have h2 : (fun t => E' (c t)) = γ := funext fun t => hEE _ (hcD t)
      rwa [h2] at this
    -- winding of the exit loop
    have hwγ : HasLoopWind γ 1 := by
      set F : ℝ → ℝ → ℂ := fun l t => ψ (l * b (c t)) (c t) - z₀ with hF
      have hFc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 1 ×ˢ univ) :=
        (Continuous.sub (hψc.comp ((continuous_fst.mul (hbcc.comp continuous_snd)).prodMk
          (hcc.comp continuous_snd))) continuous_const).continuousOn
      have hFper : ∀ l ∈ Icc (0 : ℝ) 1, Function.Periodic (F l) 1 := fun l _ t => by
        simp only [hF, hcper t]
      have hF0 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, F l t ≠ 0 := fun l _ t => by
        simp only [hF]; exact sub_ne_zero.2 ((hb (c t) (hcA t) (hcz t)).2.2.2.2.2 _)
      have hFa : HasLoopWind (F 0) 1 := by
        have : F 0 = fun t => c t - z₀ := by funext t; simp [hF, hψ0]
        rw [this]; exact hw
      have h1 := hasLoopWind_of_continuousOn_family F hFc hFper hF0 hFa 1 ⟨zero_le_one, le_rfl⟩
      have hF1 : F 1 = fun t => γ t - z₀ := by funext t; simp [hF, hγdef, hExdef]
      rw [hF1] at h1
      set H : ℝ → ℝ → ℂ := fun l t => γ t - ((1 - l : ℝ) : ℂ) * z₀ with hH
      have hHc : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ univ) :=
        (Continuous.sub (hγc.comp continuous_snd)
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
            continuous_const)).continuousOn
      have hHper : ∀ l ∈ Icc (0 : ℝ) 1, Function.Periodic (H l) 1 := fun l _ t => by
        simp only [hH, hγper t]
      have hH0 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, H l t ≠ 0 := by
        intro l hl t h
        have h' : γ t = ((1 - l : ℝ) : ℂ) * z₀ := sub_eq_zero.1 h
        have hn := congrArg norm h'
        rw [hγ1 t, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hl.2])] at hn
        have : (1 - l) * ‖z₀‖ ≤ ‖z₀‖ := by
          have := norm_nonneg z₀; nlinarith [hl.1]
        linarith
      have hHa : HasLoopWind (H 0) 1 := by
        have : H 0 = fun t => γ t - z₀ := by funext t; simp [hH]
        rw [this]; exact h1
      have h2 := hasLoopWind_of_continuousOn_family H hHc hHper hH0 hHa 1 ⟨zero_le_one, le_rfl⟩
      have hH1 : H 1 = γ := by funext t; simp [hH]
      rwa [hH1] at h2
    exact exists_strictMono_lift_of_hasLoopWind_one γ hwγ hγ1 hinj

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z))) :
    ∃ (E : ℂ → ℂ) (b : ℂ → ℝ), ContinuousOn E (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      ContinuousOn b (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → E z ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ b z) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, E z = z ∧ b z = 0) ∧
      (∀ B : ℝ, IsCompact {z | z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ z₀ ∧ b z ≤ B}) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1, p ≠ z₀ → ∀ q ∈ closedBall (0 : ℂ) 1, q ≠ z₀ →
        E p = E q → b q ≤ b p → ∃ σ : ℝ → ℂ, σ 0 = p ∧ σ (b p - b q) = q ∧
          ∀ τ ∈ Icc 0 (b p - b q), σ τ ∈ closedBall (0 : ℂ) 1 ∧
            HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 (b p - b q)) τ) ∧
      (∀ (σ : ℝ → ℂ) (s : ℝ), 0 ≤ s → σ 0 ≠ z₀ →
        (∀ τ ∈ Icc 0 s, σ τ ∈ closedBall (0 : ℂ) 1 ∧
          HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 s) τ) →
        σ s ≠ z₀ ∧ E (σ s) = E (σ 0) ∧ b (σ s) = b (σ 0) - s) ∧
      ∀ c : ℝ → ℂ, ContDiff ℝ 1 c → (∀ t, c t ∈ closedBall (0 : ℂ) 1) →
        (∀ t, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
        HasLoopWind (fun t => c t - z₀) 1 →
        ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
          ∀ t, E (c t) = ccwLoop 1 (θ t) :=
  exists_leafCoordinates_aux e he z₀ hz₀ hV hL hS

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Coordinates along the characteristic leaves of a disk. Let `e : ℂ → V 1` be smooth, with characteristic
field vanishing at `z₀` in the open unit disk `B`, every leaf of the closed unit disk `D` issuing from `z₀` and
reaching the unit circle, and `e*λ₀(i z) > 0` on the unit circle. There are continuous functions on `D \ {z₀}`,
the exit point `E` with values in the unit circle and the exit time `b ≥ 0`, with `E z = z` and `b z = 0` on the
unit circle, such that:
* the sets `{b ≤ B}` in `D \ {z₀}` are compact;
* if `E p = E q` and `b q ≤ b p`, then an integral curve of the characteristic field in `D` runs from `p` to `q`
  in time `b p - b q`;
* along an integral curve in `D` that starts outside `z₀`, `E` is constant and `b` decreases at unit speed;
* for a `C¹` loop `c` in `D`, transverse to the characteristic field and winding once around `z₀`, one has
  `E(c(t)) = e^{2πiθ(t)}` with `θ` continuous, strictly increasing and `θ(t + 1) = θ(t) + 1`. -/
theorem exists_leafCoordinates (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z))) :
    ∃ (E : ℂ → ℂ) (b : ℂ → ℝ), ContinuousOn E (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      ContinuousOn b (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → E z ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ b z) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, E z = z ∧ b z = 0) ∧
      (∀ B : ℝ, IsCompact {z | z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ z₀ ∧ b z ≤ B}) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1, p ≠ z₀ → ∀ q ∈ closedBall (0 : ℂ) 1, q ≠ z₀ →
        E p = E q → b q ≤ b p → ∃ σ : ℝ → ℂ, σ 0 = p ∧ σ (b p - b q) = q ∧
          ∀ τ ∈ Icc 0 (b p - b q), σ τ ∈ closedBall (0 : ℂ) 1 ∧
            HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 (b p - b q)) τ) ∧
      (∀ (σ : ℝ → ℂ) (s : ℝ), 0 ≤ s → σ 0 ≠ z₀ →
        (∀ τ ∈ Icc 0 s, σ τ ∈ closedBall (0 : ℂ) 1 ∧
          HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 s) τ) →
        σ s ≠ z₀ ∧ E (σ s) = E (σ 0) ∧ b (σ s) = b (σ 0) - s) ∧
      ∀ c : ℝ → ℂ, ContDiff ℝ 1 c → (∀ t, c t ∈ closedBall (0 : ℂ) 1) →
        (∀ t, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
        HasLoopWind (fun t => c t - z₀) 1 →
        ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
          ∀ t, E (c t) = ccwLoop 1 (θ t) := by
  first
  | exact _root_.solution e he z₀ hz₀ hV hL hS
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
