import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Theorems.Thm_FiniteEnergyPlane_lt_of_le_of_hasDerivWithinAt_pos_at_level
import Theorems.Thm_FiniteEnergyPlane_existsUnique_integralCurve_of_lipschitzWith_of_bounded
import Theorems.Thm_FiniteEnergyPlane_exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact
import Mathlib.Analysis.Calculus.Deriv.MeanValue

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem exists_integralCurve_tendsto_atBot_of_sublevel_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (Q : E → ℝ) (hQ : ContDiff ℝ 1 Q) (q : ℝ) (x₀ : E)
    (hN : IsCompact {x | Q x ≤ q}) (hY0 : Y x₀ = 0)
    (hpos : ∀ x, Q x ≤ q → x ≠ x₀ → Q x₀ < Q x ∧ 0 < fderiv ℝ Q x (Y x))
    (x : E) (hx : Q x ≤ q) :
    ∃ σ : ℝ → E, σ 0 = x ∧ Tendsto σ atBot (𝓝 x₀) ∧
      ∀ τ ≤ 0, Q (σ τ) ≤ Q x ∧ HasDerivAt σ (Y (σ τ)) τ := by
  classical
  by_cases hxx : x = x₀
  · refine ⟨fun _ => x₀, hxx.symm, tendsto_const_nhds, fun τ _ => ⟨by rw [hxx], ?_⟩⟩
    rw [hY0]; exact hasDerivAt_const τ x₀
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hQc : Continuous Q := hQ.continuous
  have hWc : Continuous fun z => fderiv ℝ Q z (Y z) :=
    (hQ.continuous_fderiv (by norm_num)).clm_apply hY.continuous
  -- a bounded, globally Lipschitz field that agrees with `Y` on the sublevel set
  obtain ⟨R, hR⟩ := hN.isBounded.subset_closedBall (0 : E)
  let c : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set Yt : E → E := fun z => c z • Y z with hYt
  have hYtC : ContDiff ℝ 1 Yt := (c.contDiff (n := 1)).smul hY
  have hYtS : HasCompactSupport Yt := c.hasCompactSupport.smul_right
  obtain ⟨L, hL⟩ := hYtC.lipschitzWith_of_hasCompactSupport hYtS (by norm_num)
  obtain ⟨B, hB⟩ := hYtS.exists_bound_of_continuous hYtC.continuous
  have hYtY : ∀ z, Q z ≤ q → Yt z = Y z := by
    intro z hz
    have : c z = 1 := c.one_of_mem_closedBall
      (closedBall_subset_closedBall (by show R ≤ |R| + 1; linarith [le_abs_self R]) (hR hz))
    simp [hYt, this]
  obtain ⟨σ, ⟨hσ0, hσ⟩, -⟩ := existsUnique_integralCurve_of_lipschitzWith_of_bounded hL hB x
  have hchain : ∀ t, Q (σ t) ≤ q → HasDerivAt (fun s => Q (σ s)) (fderiv ℝ Q (σ t) (Y (σ t))) t := by
    intro t ht
    have := ((hQ.differentiable (by norm_num)) (σ t)).hasFDerivAt.comp_hasDerivAt t (hσ t)
    rw [hYtY _ ht] at this
    exact this
  have hQσ : Continuous fun s => Q (σ s) :=
    hQc.comp (continuous_iff_continuousAt.mpr fun t => (hσ t).continuousAt)
  -- backward invariance
  have hback : ∀ t ≤ 0, Q (σ t) ≤ Q x := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · rw [h, hσ0]
    by_contra hcon
    have := lt_of_le_of_hasDerivWithinAt_pos_at_level (g := fun s => Q (σ s)) (q := Q x) h
      hQσ.continuousOn (fun u _ hu => ⟨_, (hpos (σ u) (hu.le.trans hx) (fun h0 => by
        have h1 := (hpos x hx hxx).1
        have h2 : Q (σ u) = Q x := hu
        rw [← h2, h0] at h1; exact lt_irrefl _ h1)).2,
        (hchain u (hu.le.trans hx)).hasDerivWithinAt⟩) (not_le.1 hcon).le
    simp only [hσ0] at this
    exact lt_irrefl _ this
  have hin : ∀ t ≤ 0, Q (σ t) ≤ q := fun t ht => (hback t ht).trans hx
  have hmono : ∀ a b, a ≤ b → b ≤ 0 → Q (σ a) ≤ Q (σ b) := by
    intro a b hab hb
    have hM : MonotoneOn (fun s => Q (σ s)) (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (f' := fun s => fderiv ℝ Q (σ s) (Y (σ s))) hQσ.continuousOn
      · intro t ht
        exact (hchain t (hin t ((interior_subset ht).2.trans hb))).hasDerivWithinAt
      · intro t ht
        by_cases h0 : σ t = x₀
        · simp [h0, hY0]
        · exact (hpos _ (hin t ((interior_subset ht).2.trans hb)) h0).2.le
    exact hM ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  refine ⟨σ, hσ0, ?_, fun τ hτ => ⟨hback τ hτ, by rw [← hYtY _ (hin τ hτ)]; exact hσ τ⟩⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : IsCompact ({z | Q z ≤ q} ∩ {z | ε ≤ dist z x₀}) :=
    hN.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  rcases ({z | Q z ≤ q} ∩ {z | ε ≤ dist z x₀}).eq_empty_or_nonempty with hKe | hne
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    by_contra hd
    have : σ t ∈ ({z | Q z ≤ q} ∩ {z | ε ≤ dist z x₀}) := ⟨hin t ht, not_lt.1 hd⟩
    rw [hKe] at this
    exact this
  obtain ⟨m, hmK, hm⟩ := hK.exists_isMinOn hne hQc.continuousOn
  have hm0 : m ≠ x₀ := by
    intro h; have := hmK.2; rw [mem_setOf_eq, h, dist_self] at this; linarith
  have hδ : Q x₀ < Q m := (hpos m hmK.1 hm0).1
  have hex : ∃ t₁ ≤ (0 : ℝ), Q (σ t₁) < Q m := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨T, hT⟩ := exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact
      (hN.inter_right (isClosed_le (continuous_const (y := Q m)) hQc)) hQc.continuousOn
      hWc.continuousOn (fun z hz => (hpos z hz.1 (fun h => by
        have := hz.2; rw [mem_setOf_eq, h] at this; linarith)).2)
    have := hT σ (-(|T| + 1)) 0 (by linarith [abs_nonneg T])
      (fun t ht => ⟨hin t ht.2, hcon t ht.2⟩) (fun t ht => hchain t (hin t ht.2))
    linarith [le_abs_self T]
  obtain ⟨t₁, ht₁0, ht₁⟩ := hex
  filter_upwards [eventually_le_atBot t₁] with t ht
  by_contra hd
  have h1 := hm (show σ t ∈ _ from ⟨hin t (ht.trans ht₁0), not_lt.1 hd⟩)
  simp only [mem_setOf_eq] at h1
  linarith [hmono t t₁ ht ht₁0]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (Q : E → ℝ) (hQ : ContDiff ℝ 1 Q) (q : ℝ) (x₀ : E)
    (hN : IsCompact {x | Q x ≤ q}) (hY0 : Y x₀ = 0)
    (hpos : ∀ x, Q x ≤ q → x ≠ x₀ → Q x₀ < Q x ∧ 0 < fderiv ℝ Q x (Y x))
    (x : E) (hx : Q x ≤ q) :
    ∃ σ : ℝ → E, σ 0 = x ∧ Tendsto σ atBot (𝓝 x₀) ∧
      ∀ τ ≤ 0, Q (σ τ) ≤ Q x ∧ HasDerivAt σ (Y (σ τ)) τ :=
  exists_integralCurve_tendsto_atBot_of_sublevel_aux Y hY Q hQ q x₀ hN hY0 hpos x hx

end

namespace FiniteEnergyPlane

open Filter Topology

/-- Backward integral curves in a sublevel set of a strictly increasing function. Let `Y` be a `C¹` vector
field on a finite-dimensional real normed space with `Y x₀ = 0`, and let `Q` be a `C¹` function such that
`N = {Q ≤ q}` is compact and, at every point `x ≠ x₀` of `N`, `Q x > Q x₀` and the derivative of `Q` along
`Y` is positive. Through every `x` in `N` there is an integral curve of `Y` on `(-∞, 0]` that stays in
`{Q ≤ Q x}` and tends to `x₀` at `-∞`. -/
theorem exists_integralCurve_tendsto_atBot_of_sublevel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (Q : E → ℝ) (hQ : ContDiff ℝ 1 Q) (q : ℝ) (x₀ : E)
    (hN : IsCompact {x | Q x ≤ q}) (hY0 : Y x₀ = 0)
    (hpos : ∀ x, Q x ≤ q → x ≠ x₀ → Q x₀ < Q x ∧ 0 < fderiv ℝ Q x (Y x))
    (x : E) (hx : Q x ≤ q) :
    ∃ σ : ℝ → E, σ 0 = x ∧ Tendsto σ atBot (𝓝 x₀) ∧
      ∀ τ ≤ 0, Q (σ τ) ≤ Q x ∧ HasDerivAt σ (Y (σ τ)) τ := by
  first
  | exact _root_.solution Y hY Q hQ q x₀ hN hY0 hpos x hx
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
