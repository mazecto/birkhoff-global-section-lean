import Mathlib

section


open Set Filter Topology
open scoped ContDiff

namespace SmoothLoop

/-- A smooth family of `1`-periodic loops is a smooth family of functions on the unit circle. -/
private theorem exists_contDiff_circle_family_aux {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G × ℝ → F) (hf : ContDiff ℝ ∞ f) (hper : ∀ τ t, f (τ, t + 1) = f (τ, t)) :
    ∃ k : G × (Fin 2 → ℝ) → F, ContDiff ℝ ∞ k ∧
      ∀ τ t, k (τ, ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) = f (τ, t) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hperZ : ∀ τ t (n : ℤ), f (τ, t + n) = f (τ, t) := by
    intro τ t n
    have h2 : Function.Periodic (fun t => f (τ, t)) 1 := hper τ
    have := h2.int_mul n t
    simpa using this
  let c : (Fin 2 → ℝ) → ℂ := fun u => (u 0 : ℂ) + (u 1 : ℂ) * Complex.I
  have hc : ContDiff ℝ ∞ c := by
    have h0 : ContDiff ℝ ∞ fun u : Fin 2 → ℝ => (u 0 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)
    have h1 : ContDiff ℝ ∞ fun u : Fin 2 → ℝ => (u 1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)
    exact h0.add (h1.mul contDiff_const)
  have hcn : ∀ u, ‖c u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    intro u; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [c]; ring
  let a : (Fin 2 → ℝ) → ℝ := fun u => Complex.arg (c u) / (2 * Real.pi)
  -- the exponential determines the parameter up to an integer
  have hexp : ∀ z : ℂ, z ≠ 0 → ∀ x y : ℝ, z = ‖z‖ * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) →
      z = ‖z‖ * Complex.exp ((2 * Real.pi * y : ℝ) * Complex.I) → ∃ n : ℤ, x = y + n := by
    intro z hz x y h1 h2
    have hz' : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
    have h3 := mul_left_cancel₀ hz' (h1.symm.trans h2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨n, ?_⟩
    have h4 := congrArg Complex.im hn
    simp at h4
    have : (2 * Real.pi) * (x - y - n) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hpi]
  have ha : ∀ u, c u = ‖c u‖ * Complex.exp ((2 * Real.pi * a u : ℝ) * Complex.I) := by
    intro u
    have : 2 * Real.pi * a u = Complex.arg (c u) := by simp only [a]; field_simp
    rw [this]; exact (Complex.norm_mul_exp_arg_mul_I (c u)).symm
  let χ : (Fin 2 → ℝ) → ℝ := fun u => Real.smoothTransition (4 * (u 0 ^ 2 + u 1 ^ 2) - 1)
  have hq : ContDiff ℝ ∞ fun u : Fin 2 → ℝ => 4 * (u 0 ^ 2 + u 1 ^ 2) - 1 :=
    (contDiff_const.mul (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2))).sub
      contDiff_const
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hq
  refine ⟨fun p => χ p.2 • f (p.1, a p.2), contDiff_iff_contDiffAt.2 ?_, ?_⟩
  · rintro ⟨τ, u⟩
    by_cases hu : c u = 0
    · have h0 : 4 * (u 0 ^ 2 + u 1 ^ 2) - 1 < 0 := by rw [← hcn, hu]; norm_num
      have : (fun p : G × (Fin 2 → ℝ) => χ p.2 • f (p.1, a p.2)) =ᶠ[𝓝 (τ, u)] fun _ => 0 := by
        have h1 : ∀ᶠ p : G × (Fin 2 → ℝ) in 𝓝 (τ, u), 4 * (p.2 0 ^ 2 + p.2 1 ^ 2) - 1 < 0 :=
          (hq.continuous.comp continuous_snd).continuousAt.eventually (gt_mem_nhds h0)
        filter_upwards [h1] with p hp
        simp only [χ, Real.smoothTransition.zero_of_nonpos hp.le, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · let L : (Fin 2 → ℝ) → ℝ := fun v => a u + (Complex.log (c v / c u)).im / (2 * Real.pi)
      have h1 : c u / c u ∈ Complex.slitPlane := by
        rw [div_self hu]; exact Complex.one_mem_slitPlane
      have hL : ContDiffAt ℝ ∞ L u := by
        have a1 : ContDiffAt ℝ ∞ (fun v => Complex.log (c v / c u)) u :=
          ContDiffAt.comp u (g := Complex.log) (f := fun v => c v / c u)
            ((Complex.contDiffAt_log h1).restrict_scalars ℝ) (hc.div_const _).contDiffAt
        exact contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp u a1).div_const _)
      have h2 : ContDiffAt ℝ ∞ (fun p : G × (Fin 2 → ℝ) => χ p.2 • f (p.1, L p.2)) (τ, u) :=
        (hχ.comp contDiff_snd).contDiffAt.smul
          (hf.contDiffAt.comp (τ, u) (contDiffAt_fst.prodMk
            (ContDiffAt.comp (τ, u) (g := L) (f := Prod.snd) hL contDiffAt_snd)))
      refine h2.congr_of_eventuallyEq ?_
      have h3 : ∀ᶠ p : G × (Fin 2 → ℝ) in 𝓝 (τ, u), c p.2 ≠ 0 :=
        (hc.continuous.comp continuous_snd).continuousAt.eventually_ne hu
      filter_upwards [h3] with p hp
      have h4 : c p.2 / c u ≠ 0 := div_ne_zero hp hu
      have h5 : c p.2 = ‖c p.2‖ * Complex.exp ((2 * Real.pi * L p.2 : ℝ) * Complex.I) := by
        have e1 : 2 * Real.pi * L p.2 = 2 * Real.pi * a u + (Complex.log (c p.2 / c u)).im := by
          simp only [L]; field_simp
        rw [e1, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.log_im]
        have e2 := Complex.norm_mul_exp_arg_mul_I (c p.2 / c u)
        have e3 := ha u
        have hn : (‖c u‖ : ℂ) ≠ 0 := by simpa using hu
        rw [norm_div, Complex.ofReal_div] at e2
        have hn' : (‖c p.2‖ : ℂ) ≠ 0 := by simpa using hp
        have e5 : Complex.exp ((2 * Real.pi * a u : ℝ) * Complex.I) = c u / ‖c u‖ := by
          rw [eq_div_iff hn, mul_comm]; exact e3.symm
        have e6 : Complex.exp (Complex.arg (c p.2 / c u) * Complex.I) =
            c p.2 / c u * (‖c u‖ / ‖c p.2‖) := by
          generalize Complex.exp (Complex.arg (c p.2 / c u) * Complex.I) = E at e2
          rw [← e2]; field_simp
        rw [e5, e6]; field_simp
      obtain ⟨n, hn⟩ := hexp _ hp _ _ (ha p.2) h5
      show χ p.2 • f (p.1, a p.2) = _
      rw [hn, hperZ]
  · intro τ t
    set u : Fin 2 → ℝ := ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] with hu
    have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by simp [hu]
    have hn : ‖c u‖ = 1 := by
      have := hcn u; rw [h1] at this
      nlinarith [norm_nonneg (c u)]
    have h2 : c u = ‖c u‖ * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      rw [hn, Complex.exp_mul_I]; simp [c, hu]
    have h3 : c u ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact one_ne_zero
    obtain ⟨n, hn'⟩ := hexp _ h3 _ _ (ha u) h2
    show χ u • f (τ, a u) = _
    rw [hn', hperZ]
    simp only [χ, h1]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), one_smul]

end SmoothLoop

open SmoothLoop

private theorem solution {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G × ℝ → F) (hf : ContDiff ℝ ∞ f) (hper : ∀ τ t, f (τ, t + 1) = f (τ, t)) :
    ∃ k : G × (Fin 2 → ℝ) → F, ContDiff ℝ ∞ k ∧
      ∀ τ t, k (τ, ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) = f (τ, t) :=
  exists_contDiff_circle_family_aux f hf hper

end

open Set Filter Topology
open scoped ContDiff

namespace SmoothLoop

/-- Smooth families of loops as functions on the circle. Let `f : G × ℝ → F` be smooth and `1`-periodic
in the second variable. Then there is a smooth map `k : G × ℝ² → F` with
`k (τ, (cos 2πt, sin 2πt)) = f (τ, t)`. -/
theorem exists_contDiff_circle_family {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G × ℝ → F) (hf : ContDiff ℝ ∞ f) (hper : ∀ τ t, f (τ, t + 1) = f (τ, t)) :
    ∃ k : G × (Fin 2 → ℝ) → F, ContDiff ℝ ∞ k ∧
      ∀ τ t, k (τ, ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) = f (τ, t) := by
  first
  | exact _root_.solution f hf hper
  | (apply _root_.solution <;> assumption)

end SmoothLoop
