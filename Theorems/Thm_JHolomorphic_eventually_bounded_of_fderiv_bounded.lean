import Definitions.Def_JHolomorphic_Setting
import Mathlib

section




namespace JHolomorphic

open Filter Topology Set Metric
open scoped ContDiff

private theorem eventually_bounded_of_fderiv_bounded_aux {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set X) (hU : IsOpen U) (hUc : IsPreconnected U)
    (b : ℕ → X → F) (z₀ : X) (hz₀ : z₀ ∈ U) (hb0 : ∃ A : ℝ, ∀ᶠ k in atTop, ‖b k z₀‖ ≤ A)
    (hgrad : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, DifferentiableAt ℝ (b k) z ∧ ‖fderiv ℝ (b k) z‖ ≤ M)
    (K : Set X) (hK : K ⊆ U) (hKc : IsCompact K) :
    ∃ A : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ‖b k z‖ ≤ A := by
  have hloc : ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U ∧ ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z₁ ∈ ball z r, ∀ z₂ ∈ ball z r,
      ‖b k z₁ - b k z₂‖ ≤ M := by
    intro z hz
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hz
    have hcb : closedBall z (r / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrU
    obtain ⟨M, hM⟩ := hgrad _ hcb (isCompact_closedBall _ _)
    refine ⟨r / 2, half_pos hr, ball_subset_closedBall.trans hcb, max M 0 * r, ?_⟩
    filter_upwards [hM] with k hk z₁ h₁ z₂ h₂
    have hmv := (convex_closedBall z (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (f := b k) (C := max M 0) (fun w hw => (hk w hw).1) (fun w hw => (hk w hw).2.trans (le_max_left _ _))
      (ball_subset_closedBall h₂) (ball_subset_closedBall h₁)
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    have h1 := mem_ball.1 h₁
    have h2 := mem_ball.1 h₂
    rw [← dist_eq_norm]
    have := dist_triangle_right z₁ z₂ z
    linarith
  set P : X → Prop := fun z => ∃ A : ℝ, ∀ᶠ k in atTop, ‖b k z‖ ≤ A with hP
  have hstep : ∀ z r, ∀ M : ℝ, (∀ᶠ k in atTop, ∀ z₁ ∈ ball z r, ∀ z₂ ∈ ball z r, ‖b k z₁ - b k z₂‖ ≤ M) →
      ∀ x ∈ ball z r, ∀ y ∈ ball z r, P x → P y := by
    rintro z r M hM x hx y hy ⟨A, hA⟩
    refine ⟨M + A, ?_⟩
    filter_upwards [hM, hA] with k h1 h2
    calc ‖b k y‖ = ‖(b k y - b k x) + b k x‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h1 y hy x hx) h2)
  have hSo : IsOpen {z | z ∈ U ∧ P z} := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r, hr, hrU, M, hM⟩ := hloc z hz.1
    exact ⟨r, hr, fun z' hz' => ⟨hrU hz', hstep z r M hM z (mem_ball_self hr) z' hz' hz.2⟩⟩
  have hTo : IsOpen {z | z ∈ U ∧ ¬ P z} := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r, hr, hrU, M, hM⟩ := hloc z hz.1
    exact ⟨r, hr, fun z' hz' => ⟨hrU hz', fun h => hz.2 (hstep z r M hM z' hz' z (mem_ball_self hr) h)⟩⟩
  have hsub : U ⊆ {z | z ∈ U ∧ P z} := by
    refine IsPreconnected.subset_left_of_subset_union hSo hTo ?_ ?_ ⟨z₀, hz₀, hz₀, hb0⟩ hUc
    · exact Set.disjoint_left.2 fun z h1 h2 => h2.2 h1.2
    · intro z hz
      by_cases h : P z
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
  refine IsCompact.induction_on (p := fun s => ∃ A : ℝ, ∀ᶠ k in atTop, ∀ z ∈ s, ‖b k z‖ ≤ A) hKc
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨A, hA⟩
    exact ⟨A, hA.mono fun k hk z hz => hk z (hst hz)⟩
  · rintro s t ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨max A B, ?_⟩
    filter_upwards [hA, hB] with k h1 h2 z hz
    rcases hz with hz | hz
    · exact (h1 z hz).trans (le_max_left _ _)
    · exact (h2 z hz).trans (le_max_right _ _)
  · intro z hz
    have hzU := hK hz
    obtain ⟨r, hr, hrU, M, hM⟩ := hloc z hzU
    obtain ⟨A, hA⟩ := (hsub hzU).2
    refine ⟨ball z r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr), M + A, ?_⟩
    filter_upwards [hM, hA] with k h1 h2 y hy
    calc ‖b k y‖ = ‖(b k y - b k z) + b k z‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h1 y hy z (mem_ball_self hr)) h2)

end JHolomorphic

open JHolomorphic

open Filter Topology Set Metric
open scoped ContDiff

private theorem solution {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set X) (hU : IsOpen U) (hUc : IsPreconnected U)
    (b : ℕ → X → F) (z₀ : X) (hz₀ : z₀ ∈ U) (hb0 : ∃ A : ℝ, ∀ᶠ k in atTop, ‖b k z₀‖ ≤ A)
    (hgrad : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, DifferentiableAt ℝ (b k) z ∧ ‖fderiv ℝ (b k) z‖ ≤ M)
    (K : Set X) (hK : K ⊆ U) (hKc : IsCompact K) :
    ∃ A : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ‖b k z‖ ≤ A :=
  eventually_bounded_of_fderiv_bounded_aux U hU hUc b z₀ hz₀ hb0 hgrad K hK hKc

end

namespace JHolomorphic

open Filter Topology Set Metric
open scoped ContDiff

/-- Locally bounded derivatives and a bound at one point give bounds on compact sets. Let `U` be open and connected, and let
`b k` be maps that, on every compact subset of `U` and for large `k`, are differentiable with derivatives bounded independently
of `k`. If `b k z₀` is bounded for large `k` at some `z₀ ∈ U`, then on every compact subset of `U` the maps `b k` are bounded
independently of `k`, for large `k`. -/
theorem eventually_bounded_of_fderiv_bounded {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set X) (hU : IsOpen U) (hUc : IsPreconnected U)
    (b : ℕ → X → F) (z₀ : X) (hz₀ : z₀ ∈ U) (hb0 : ∃ A : ℝ, ∀ᶠ k in atTop, ‖b k z₀‖ ≤ A)
    (hgrad : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, DifferentiableAt ℝ (b k) z ∧ ‖fderiv ℝ (b k) z‖ ≤ M)
    (K : Set X) (hK : K ⊆ U) (hKc : IsCompact K) :
    ∃ A : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ‖b k z‖ ≤ A := by
  first
  | exact _root_.solution U hU hUc b z₀ hz₀ hb0 hgrad K hK hKc
  | (apply _root_.solution <;> assumption)

end JHolomorphic
