import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Theorems.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul
import Theorems.Thm_JHolomorphic_fderiv_fderiv_inr_inl_eq_zero

section




namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

private theorem deriv_dbarJ_eq_fderiv_chart_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u₀ : ℂ → E) (r : ℝ) (hr : 0 < r) (Φ : ℂ × E → E)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ E)
    (f : ℂ × (E × (ℂ →L[ℝ] E)) → E)
    (hf : ∀ x, f x = fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I)))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hJ : DifferentiableAt ℝ J (u₀ z)) (η : ℂ → E)
    (hη : DifferentiableAt ℝ η z) :
    deriv (fun τ : ℝ => dbarJ J (u₀ + τ • η) z) 0 =
      fderiv ℝ (fun x => f (z, x)) 0 (η z, fderiv ℝ η z) := by
  have hopen : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : E) r) := isOpen_ball.prod isOpen_ball
  have hpmem : ((z, 0) : ℂ × E) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : E) r := ⟨hz, mem_ball_self hr⟩
  have hΦp : ContDiffAt ℝ ∞ Φ (z, 0) :=
    (hΦ.mono (Set.prod_mono ball_subset_closedBall le_rfl)).contDiffAt (hopen.mem_nhds hpmem)
  have hΦ2 : ContDiffAt ℝ 2 Φ (z, 0) := hΦp.of_le (by first | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) | simp)
  have hΦd : DifferentiableAt ℝ Φ (z, 0) := hΦp.differentiableAt (by simp)
  have hD : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (z, 0)) (z, 0) :=
    ((hΦp.fderiv_right (m := 1) (by first | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) | simp)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hz0 := hΦ0 z (ball_subset_closedBall hz)
  -- u₀ near z
  have hu_ev : (fun w => Φ (w, 0)) =ᶠ[𝓝 z] u₀ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hΦ0 w (ball_subset_closedBall hw)).1
  have hu : HasFDerivAt u₀ ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ E)) z :=
    (hΦd.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : E))).congr_of_eventuallyEq
      hu_ev.symm
  -- (i) vertical derivative is the identity
  have hi : ∀ w : E, fderiv ℝ Φ (z, 0) (0, w) = w := by
    intro w
    have hc := (hΦd.hasFDerivAt.comp (0 : E) (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (0 : E))).fderiv
    have h2 : fderiv ℝ Φ (z, 0) (0, w) = fderiv ℝ (fun v => Φ (z, v)) 0 w := by
      change _ = fderiv ℝ (Φ ∘ fun v => (z, v)) 0 w
      rw [hc]
      simp
    rw [h2, hz0.2]
    rfl
  -- (iv) mixed term vanishes
  have hL : ∀ᶠ w in 𝓝 z, fderiv ℝ (fun v => Φ (w, v)) (0 : E) = ContinuousLinearMap.id ℝ E := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hΦ0 w (ball_subset_closedBall hw)).2
  have hiv : ∀ (a : ℂ) (h : E), fderiv ℝ (fderiv ℝ Φ) (z, 0) (0, h) (a, 0) = 0 :=
    fderiv_fderiv_inr_inl_eq_zero Φ z 0 _ hΦ2 hL
  -- LHS
  have hlhs := (hasDerivAt_dbarJ_add_smul J u₀ η z hu.differentiableAt hη hJ).deriv
  rw [hlhs, hu.fderiv]
  -- RHS
  have hfz : (fun x => f (z, x)) = fun x : E × (ℂ →L[ℝ] E) =>
      fderiv ℝ Φ (z, x.1) (1, x.2 1) +
        J (Φ (z, x.1)) (fderiv ℝ Φ (z, x.1) (Complex.I, x.2 Complex.I)) := funext fun x => hf (z, x)
  rw [hfz]
  have hι : HasFDerivAt (fun x : E × (ℂ →L[ℝ] E) => ((z, x.1) : ℂ × E))
      ((ContinuousLinearMap.inr ℝ ℂ E).comp (ContinuousLinearMap.fst ℝ E (ℂ →L[ℝ] E))) 0 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (0 : E)).comp (0 : E × (ℂ →L[ℝ] E)) (hasFDerivAt_fst)
  have hDι := hD.comp (0 : E × (ℂ →L[ℝ] E)) hι
  have hA : ∀ c : ℂ, HasFDerivAt (fun x : E × (ℂ →L[ℝ] E) => ((c, x.2 c) : ℂ × E))
      ((ContinuousLinearMap.inr ℝ ℂ E).comp
        ((ContinuousLinearMap.apply ℝ E c).comp (ContinuousLinearMap.snd ℝ E (ℂ →L[ℝ] E)))) 0 := by
    intro c
    have h1 := ((ContinuousLinearMap.apply ℝ E c).comp
      (ContinuousLinearMap.snd ℝ E (ℂ →L[ℝ] E))).hasFDerivAt (x := (0 : E × (ℂ →L[ℝ] E)))
    have h2 := (hasFDerivAt_prodMk_right (𝕜 := ℝ) c (0 : E)).comp (0 : E × (ℂ →L[ℝ] E)) h1
    simpa [Function.comp_def] using h2
  have hJp : HasFDerivAt J (fderiv ℝ J (u₀ z)) (Φ (z, 0)) := by rw [hz0.1]; exact hJ.hasFDerivAt
  have hJι := hJp.comp (0 : E × (ℂ →L[ℝ] E)) (hΦd.hasFDerivAt.comp (0 : E × (ℂ →L[ℝ] E)) hι)
  have hF := (hDι.clm_apply (hA 1)).add (hJι.clm_apply (hDι.clm_apply (hA Complex.I)))
  have hF' : HasFDerivAt (fun x : E × (ℂ →L[ℝ] E) =>
      fderiv ℝ Φ (z, x.1) (1, x.2 1) +
        J (Φ (z, x.1)) (fderiv ℝ Φ (z, x.1) (Complex.I, x.2 Complex.I))) _ 0 := hF
  rw [hF'.fderiv]
  simp [hi, hiv, hz0.1]
  abel

end JHolomorphic

open JHolomorphic

open Metric
open scoped ContDiff

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u₀ : ℂ → E) (r : ℝ) (hr : 0 < r) (Φ : ℂ × E → E)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ E)
    (f : ℂ × (E × (ℂ →L[ℝ] E)) → E)
    (hf : ∀ x, f x = fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I)))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hJ : DifferentiableAt ℝ J (u₀ z)) (η : ℂ → E)
    (hη : DifferentiableAt ℝ η z) :
    deriv (fun τ : ℝ => dbarJ J (u₀ + τ • η) z) 0 =
      fderiv ℝ (fun x => f (z, x)) 0 (η z, fderiv ℝ η z) :=
  deriv_dbarJ_eq_fderiv_chart_aux J u₀ r hr Φ hΦ hΦ0 f hf z hz hJ η hη

end

namespace JHolomorphic

open Metric
open scoped ContDiff

/-- The first variation of `∂̄_J` at `u₀` in a chart. Let `Φ : ℂ × E → E` be smooth on
`D̄ × B(0, r)` with `Φ (z, 0) = u₀ z` and `D_v Φ (z, 0) = id` for `z ∈ D̄`, and let
`f (z, (v, P)) = DΦ(z, v)(1, P 1) + J(Φ(z, v)) DΦ(z, v)(i, P i)` (so that
`∂̄_J (w ↦ Φ (w, ξ w)) z = f (z, (ξ z, Dξ z))`). At a point `z` of the open disk where `J` is
differentiable at `u₀ z` and `η` is differentiable, `d/dτ|₀ ∂̄_J(u₀ + τ η)(z)` equals the partial derivative
of `f (z, ·)` at `0` applied to `(η z, Dη z)`. -/
theorem deriv_dbarJ_eq_fderiv_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u₀ : ℂ → E) (r : ℝ) (hr : 0 < r) (Φ : ℂ × E → E)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ E)
    (f : ℂ × (E × (ℂ →L[ℝ] E)) → E)
    (hf : ∀ x, f x = fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I)))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hJ : DifferentiableAt ℝ J (u₀ z)) (η : ℂ → E)
    (hη : DifferentiableAt ℝ η z) :
    deriv (fun τ : ℝ => dbarJ J (u₀ + τ • η) z) 0 =
      fderiv ℝ (fun x => f (z, x)) 0 (η z, fderiv ℝ η z) := by
  first
  | exact _root_.solution J u₀ r hr Φ hΦ hΦ0 f hf z hz hJ η hη
  | (apply _root_.solution <;> assumption)

end JHolomorphic
