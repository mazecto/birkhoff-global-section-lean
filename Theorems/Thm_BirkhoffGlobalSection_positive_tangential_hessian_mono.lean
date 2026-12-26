import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Theorems.Thm_BirkhoffGlobalSection_TangentialHessian_leviCivita_explicit_derivatives
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_smoothAt_of_secondCollisionFree

section




/-!
# Convexity of the Levi-Civita component is monotone in `c`

Write `K = |w - A(z)|²/2 + V_c(z)` with `V_c = V₀ + c|z|²`. With `u = w - A`, the second derivative
along a tangent vector `(ξ, η)` is `|ζ|² - u·A''[ξ,ξ] + V_c''[ξ,ξ]`, `ζ = η - DA ξ`, and tangency is
`u·ζ + V_c'ξ = 0`.
-/

namespace BirkhoffGlobalSection.HessMono

open BirkhoffGlobalSection BirkhoffGlobalSection.TangentialHessian

noncomputable section

private def A1 (μ x y : ℝ) : ℝ := (2 * x ^ 2 + 2 * y ^ 2 + μ) * y
private def A2 (μ x y : ℝ) : ℝ := (μ - 2 * x ^ 2 - 2 * y ^ 2) * x
private def L1 (μ x y a b : ℝ) : ℝ := 4 * x * y * a + (2 * x ^ 2 + 6 * y ^ 2 + μ) * b
private def L2 (μ x y a b : ℝ) : ℝ := (μ - 6 * x ^ 2 - 2 * y ^ 2) * a - 4 * x * y * b
private def B1 (x y a b : ℝ) : ℝ := 4 * y * a ^ 2 + 8 * x * a * b + 12 * y * b ^ 2
private def B2 (x y a b : ℝ) : ℝ := -12 * x * a ^ 2 - 8 * y * a * b - 4 * x * b ^ 2

private def VG (μ c r x y a b : ℝ) : ℝ :=
  kGradR μ c r ![x, y, A1 μ x y, A2 μ x y] 0 * a + kGradR μ c r ![x, y, A1 μ x y, A2 μ x y] 1 * b

private def VH (μ c r x y a b : ℝ) : ℝ :=
  ∑ k, ∑ l, (![a, b, L1 μ x y a b, L2 μ x y a b] : Phase) k *
    (![a, b, L1 μ x y a b, L2 μ x y a b] : Phase) l * kHessR μ c r ![x, y, A1 μ x y, A2 μ x y] k l

private theorem grad_split (μ c r : ℝ) (s v : Phase) :
    ∑ i, kGradR μ c r s i * v i =
      (s 2 - A1 μ (s 0) (s 1)) * (v 2 - L1 μ (s 0) (s 1) (v 0) (v 1))
      + (s 3 - A2 μ (s 0) (s 1)) * (v 3 - L2 μ (s 0) (s 1) (v 0) (v 1))
      + VG μ c r (s 0) (s 1) (v 0) (v 1) := by
  simp [Fin.sum_univ_four, VG, kGradR, dP, dZ, dD, zNormSq, A1, A2, L1, L2]
  ring

private theorem hess_split (μ c r : ℝ) (s v : Phase) :
    ∑ k, ∑ l, v k * v l * kHessR μ c r s k l =
      (v 2 - L1 μ (s 0) (s 1) (v 0) (v 1)) ^ 2 + (v 3 - L2 μ (s 0) (s 1) (v 0) (v 1)) ^ 2
      - ((s 2 - A1 μ (s 0) (s 1)) * B1 (s 0) (s 1) (v 0) (v 1)
        + (s 3 - A2 μ (s 0) (s 1)) * B2 (s 0) (s 1) (v 0) (v 1))
      + VH μ c r (s 0) (s 1) (v 0) (v 1) := by
  simp [Fin.sum_univ_four, VH, kHessR, hP, hZ, hD, dZ, dD, zNormSq, A1, A2, L1, L2, B1, B2]
  ring

private theorem VG_c (μ c c₀ r x y a b : ℝ) :
    VG μ c r x y a b = VG μ c₀ r x y a b + 2 * (c - c₀) * (x * a + y * b) := by
  simp [VG, kGradR, dP]; ring

private theorem VH_c (μ c c₀ r x y a b : ℝ) :
    VH μ c r x y a b = VH μ c₀ r x y a b + 2 * (c - c₀) * (a ^ 2 + b ^ 2) := by
  simp [Fin.sum_univ_four, VH, kHessR, hP]; ring

private theorem fderiv_eq_sum (F : Phase → ℝ) (s v : Phase) :
    fderiv ℝ F s v = ∑ i, partialDerivative F s i * v i := by
  have hv : v = ∑ i, v i • coordinateVector i := by
    ext j; simp [coordinateVector, Finset.sum_apply]
  conv_lhs => rw [hv]
  simp [partialDerivative, mul_comm]

/-- The point with the same position over the lower level, in the direction `e^{iθ}`. -/
private def lift (μ d : ℝ) (q : Phase × ℝ) : Phase :=
  let ρ := Real.sqrt ((q.1 2 - A1 μ (q.1 0) (q.1 1)) ^ 2 + (q.1 3 - A2 μ (q.1 0) (q.1 1)) ^ 2
    + 2 * d * (q.1 0 ^ 2 + q.1 1 ^ 2))
  ![q.1 0, q.1 1, A1 μ (q.1 0) (q.1 1) + ρ * Real.cos q.2, A2 μ (q.1 0) (q.1 1) + ρ * Real.sin q.2]

private theorem lift_continuous (μ d : ℝ) : Continuous (lift μ d) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [lift, A1, A2] <;> fun_prop

private theorem K_split (μ c c₀ : ℝ) (s : Phase) :
    leviCivitaHamiltonian μ c s = ((s 2 - A1 μ (s 0) (s 1)) ^ 2 + (s 3 - A2 μ (s 0) (s 1)) ^ 2) / 2
      + (c - c₀) * (s 0 ^ 2 + s 1 ^ 2)
      + leviCivitaHamiltonian μ c₀ ![s 0, s 1, A1 μ (s 0) (s 1), A2 μ (s 0) (s 1)] := by
  simp [leviCivitaHamiltonian, zNormSq, wNormSq, secondCollisionDistanceSq, A1, A2]
  ring

private theorem lift_mem {μ c c₀ : ℝ} (hμ1 : μ < 1) (hc : c₀ ≤ c) {s : Phase}
    (hs : s ∈ leftEnergyComponent μ c) (θ : ℝ) :
    lift μ (c - c₀) (s, θ) ∈ leftEnergyComponent μ c₀ := by
  have hne : (leftEnergyComponent μ c).Nonempty := ⟨s, hs⟩
  have hbase : leftCollisionPoint μ ∈ leftEnergyComponent μ c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
  have hpre : IsPreconnected (lift μ (c - c₀) '' (leftEnergyComponent μ c ×ˢ Set.univ)) :=
    (isPreconnected_connectedComponentIn.prod isPreconnected_univ).image _
      (lift_continuous _ _).continuousOn
  have hsub : lift μ (c - c₀) '' (leftEnergyComponent μ c ×ˢ Set.univ) ⊆ regularEnergyLocus μ c₀ := by
    rintro _ ⟨⟨t, φ⟩, ⟨ht, -⟩, rfl⟩
    obtain ⟨hK, hD⟩ := connectedComponentIn_subset _ _ ht
    have hd : 0 ≤ c - c₀ := by linarith
    refine ⟨?_, by simpa [lift, secondCollisionDistanceSq] using hD⟩
    rw [K_split μ c c₀] at hK
    rw [K_split μ c₀ c₀]
    simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (t 2 - A1 μ (t 0) (t 1)) ^ 2
      + (t 3 - A2 μ (t 0) (t 1)) ^ 2 + 2 * (c - c₀) * (t 0 ^ 2 + t 1 ^ 2))
    have hcs := Real.sin_sq_add_cos_sq φ
    set ρ := Real.sqrt ((t 2 - A1 μ (t 0) (t 1)) ^ 2
      + (t 3 - A2 μ (t 0) (t 1)) ^ 2 + 2 * (c - c₀) * (t 0 ^ 2 + t 1 ^ 2))
    have : ρ ^ 2 * Real.cos φ ^ 2 + ρ ^ 2 * Real.sin φ ^ 2 = ρ ^ 2 := by
      rw [← mul_add, add_comm, hcs, mul_one]
    linear_combination hK + (1 / 2) * this + (1 / 2) * hsq
  have hb : leftCollisionPoint μ ∈ lift μ (c - c₀) '' (leftEnergyComponent μ c ×ˢ Set.univ) := by
    refine ⟨(leftCollisionPoint μ, 0), ⟨hbase, trivial⟩, ?_⟩
    have h1 : (0 : ℝ) ≤ 1 - μ := by linarith
    ext i; fin_cases i <;> simp [lift, leftCollisionPoint, A1, A2, Real.sqrt_sq (Real.sqrt_nonneg _)]
  exact hpre.subset_connectedComponentIn hb hsub ⟨(s, θ), ⟨hs, trivial⟩, rfl⟩

/-- The radius over the lower level is positive. -/
private theorem radius_pos {d x y u1 u2 : ℝ} (hd0 : 0 < d) (h : ¬ (x = 0 ∧ y = 0 ∧ u1 = 0 ∧ u2 = 0)) :
    0 < u1 ^ 2 + u2 ^ 2 + 2 * d * (x ^ 2 + y ^ 2) := by
  by_contra hn
  have hn := not_lt.mp hn
  have h1 := mul_nonneg hd0.le (sq_nonneg x)
  have h2 := mul_nonneg hd0.le (sq_nonneg y)
  have h3 := sq_nonneg u1
  have h4 := sq_nonneg u2
  have k1 : d * x ^ 2 = 0 := by linarith
  have k2 : d * y ^ 2 = 0 := by linarith
  have k3 : u1 ^ 2 = 0 := by linarith
  have k4 : u2 ^ 2 = 0 := by linarith
  refine h ⟨?_, ?_, by simpa using k3, by simpa using k4⟩
  · simpa [hd0.ne'] using k1
  · simpa [hd0.ne'] using k2

/-- Pure algebra: positivity in every direction at the lower level gives positivity at the upper one. -/
private theorem mono_core {d x y u1 u2 a b ζ1 ζ2 G H E1 E2 N : ℝ} (hd0 : 0 < d)
    (hNdef : N = u1 ^ 2 + u2 ^ 2 + 2 * d * (x ^ 2 + y ^ 2)) (hN : 0 < N)
    (low : ∀ θ : ℝ, 0 < G ^ 2 / N
      - Real.sqrt N * (Real.cos θ * E1 + Real.sin θ * E2) + H)
    (ht2 : u1 * ζ1 + u2 * ζ2 + (G + 2 * d * (x * a + y * b)) = 0) :
    0 < ζ1 ^ 2 + ζ2 ^ 2 - (u1 * E1 + u2 * E2) + (H + 2 * d * (a ^ 2 + b ^ 2)) := by
  set ρ := Real.sqrt N with hρ
  -- choose the direction of `u`
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : ℝ, u1 = Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.cos θ ∧
      u2 = Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sin θ := by
    have hn : ‖(⟨u1, u2⟩ : ℂ)‖ = Real.sqrt (u1 ^ 2 + u2 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
    refine ⟨Complex.arg ⟨u1, u2⟩, ?_, ?_⟩
    · rw [← hn, Complex.norm_mul_cos_arg]
    · rw [← hn, Complex.norm_mul_sin_arg]
  set σ := Real.sqrt (u1 ^ 2 + u2 ^ 2) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσρ : σ ≤ ρ := Real.sqrt_le_sqrt (by rw [hNdef]; nlinarith [mul_nonneg hd0.le (sq_nonneg x), mul_nonneg hd0.le (sq_nonneg y)])
  have l1 := low θ
  have l2 := low (θ + Real.pi)
  rw [Real.cos_add_pi, Real.sin_add_pi] at l2
  set E := Real.cos θ * E1 + Real.sin θ * E2 with hE
  have hu : u1 * E1 + u2 * E2 = σ * E := by
    rw [hE]; linear_combination E1 * hθ1 + E2 * hθ2
  have l2' : 0 < G ^ 2 / N + ρ * E + H := by rw [hE]; linarith
  have hbound : σ * E < G ^ 2 / N + H := by
    rcases le_total 0 E with h0 | h0
    · nlinarith [mul_le_mul_of_nonneg_right hσρ h0]
    · nlinarith [mul_nonneg hσ0 (neg_nonneg.mpr h0)
        , mul_le_mul_of_nonneg_right hσρ (neg_nonneg.mpr h0)]
  -- Cauchy--Schwarz
  have hG' : G = -(u1 * ζ1 + u2 * ζ2 + 2 * d * (x * a + y * b)) := by linarith
  have hCS : G ^ 2 ≤ N * (ζ1 ^ 2 + ζ2 ^ 2 + 2 * d * (a ^ 2 + b ^ 2)) := by
    rw [hG', hNdef]
    nlinarith [sq_nonneg (u1 * ζ2 - u2 * ζ1), mul_nonneg hd0.le (sq_nonneg (u1 * a - x * ζ1)),
      mul_nonneg hd0.le (sq_nonneg (u1 * b - y * ζ1)), mul_nonneg hd0.le (sq_nonneg (u2 * a - x * ζ2)),
      mul_nonneg hd0.le (sq_nonneg (u2 * b - y * ζ2)), mul_nonneg (mul_nonneg hd0.le hd0.le)
        (sq_nonneg (x * b - y * a))]
  have hdiv : G ^ 2 / N ≤ ζ1 ^ 2 + ζ2 ^ 2 + 2 * d * (a ^ 2 + b ^ 2) := by
    rw [div_le_iff₀ hN]; linarith
  rw [hu]
  linarith

set_option maxHeartbeats 1600000 in
private theorem mono_aux (μ c₀ c : ℝ) (hμ1 : μ < 1) (hc : c₀ ≤ c)
    (h : HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c₀) (leftEnergyComponent μ c₀)) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  have hU : ∀ c', ∀ s ∈ leftEnergyComponent μ c', s ∈ U := fun c' s hs =>
    (connectedComponentIn_subset _ _ hs).2
  refine ⟨fun s hs => (leviCivita_smoothAt_of_secondCollisionFree μ c s (hU c s hs)).of_le
      (WithTop.coe_le_coe.mpr le_top), fun s hs v hv ht => ?_⟩
  rcases hc.eq_or_lt with rfl | hlt
  · exact h.2 s hs v hv ht
  -- pointwise information at the lower level
  have key : ∀ θ : ℝ, ∀ v' : Phase, v' ≠ 0 →
      ∑ i, kGradR μ c₀ (rD s) (lift μ (c - c₀) (s, θ)) i * v' i = 0 →
      0 < ∑ k, ∑ l, v' k * v' l * kHessR μ c₀ (rD s) (lift μ (c - c₀) (s, θ)) k l := by
    intro θ v' hv' ht'
    have hm := lift_mem hμ1 hc hs θ
    have hr : rD (lift μ (c - c₀) (s, θ)) = rD s := by
      simp [rD, secondCollisionDistanceSq, lift]
    have h1 := h.2 _ hm v' hv' (by
      rw [fderiv_eq_sum, ← ht']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(leviCivita_explicit_derivatives μ c₀).1 _ (hU _ _ hm) i, kGrad, hr])
    rw [(leviCivita_explicit_derivatives μ c₀).2.1 _ (hU _ _ hm) v' v'] at h1
    simpa only [kHess, hr] using h1
  rw [(leviCivita_explicit_derivatives μ c).2.1 s (hU c s hs) v v]
  rw [fderiv_eq_sum] at ht
  have ht2 : ∑ i, kGradR μ c (rD s) s i * v i = 0 := by
    rw [← ht]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(leviCivita_explicit_derivatives μ c).1 _ (hU _ _ hs) i, kGrad]
  have hK := (connectedComponentIn_subset _ _ hs).1
  show 0 < ∑ k, ∑ l, v k * v l * kHessR μ c (rD s) s k l
  rw [grad_split, VG_c μ c c₀] at ht2
  rw [hess_split, VH_c μ c c₀]
  have key' := key
  simp only [grad_split, hess_split] at key'
  simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key'
  generalize hr : rD s = r at *
  set x := s 0 with hx
  set y := s 1 with hy
  set u1 := s 2 - A1 μ x y with hu1
  set u2 := s 3 - A2 μ x y with hu2
  set a := v 0 with ha
  set b := v 1 with hb
  set d := c - c₀ with hd
  have hd0 : 0 < d := by linarith
  -- the radius over the lower level is positive
  have hN : 0 < u1 ^ 2 + u2 ^ 2 + 2 * d * (x ^ 2 + y ^ 2) := by
    refine radius_pos hd0 ?_
    rintro ⟨hx0, hy0, hu10, hu20⟩
    rw [K_split μ c c₀, ← hx, ← hy, ← hu1, ← hu2, hx0, hy0, hu10, hu20] at hK
    simp [leviCivitaHamiltonian, zNormSq, wNormSq, A1, A2] at hK
    linarith
  set N := u1 ^ 2 + u2 ^ 2 + 2 * d * (x ^ 2 + y ^ 2) with hNdef
  set ρ := Real.sqrt N with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hN
  have hρ2 : ρ ^ 2 = N := Real.sq_sqrt hN.le
  set ζ1 := v 2 - L1 μ x y a b
  set ζ2 := v 3 - L2 μ x y a b
  set G := VG μ c₀ r x y a b with hG
  set H := VH μ c₀ r x y a b with hH
  by_cases hab : a = 0 ∧ b = 0
  · -- vertical vectors
    obtain ⟨ha0, hb0⟩ := hab
    have hH0 : H = 0 := by rw [hH, ha0, hb0]; simp [VH, Fin.sum_univ_four, L1, L2]
    have hz1 : ζ1 = v 2 := by simp [ζ1, ha0, hb0, L1]
    have hz2 : ζ2 = v 3 := by simp [ζ2, ha0, hb0, L2]
    have hB1 : B1 x y a b = 0 := by simp [B1, ha0, hb0]
    have hB2 : B2 x y a b = 0 := by simp [B2, ha0, hb0]
    rw [hH0, hB1, hB2, hz1, hz2, ha0, hb0]
    have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hv (funext fun i => by fin_cases i <;> simp [hh.1, hh.2, ← ha, ← hb, ha0, hb0])
    rcases this with h2 | h3
    · have := pow_pos (abs_pos.mpr h2) 2; rw [sq_abs] at this
      nlinarith [sq_nonneg (v 3)]
    · have := pow_pos (abs_pos.mpr h3) 2; rw [sq_abs] at this
      nlinarith [sq_nonneg (v 2)]
  -- the two test directions give a bound for every unit direction
  have low : ∀ θ : ℝ, 0 < G ^ 2 / N
      - ρ * (Real.cos θ * B1 x y a b + Real.sin θ * B2 x y a b) + H := by
    intro θ
    have hcs := Real.sin_sq_add_cos_sq θ
    have h1 := key' θ ![a, b, L1 μ x y a b - G / N * (ρ * Real.cos θ),
      L2 μ x y a b - G / N * (ρ * Real.sin θ)] (by
        intro h0
        exact hab ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hG, ← hH] at h1
    have e1 : ρ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = N := by rw [hcs, mul_one, hρ2]
    have h2 := h1 (by
      have : G / N * N = G := div_mul_cancel₀ _ hN.ne'
      linear_combination (-(G / N)) * e1 - this)
    have e2 : G ^ 2 / N = (G / N) ^ 2 * N := by field_simp
    rw [e2]
    nlinarith [h2, e1]
  exact mono_core hd0 hNdef hN low ht2

end

end BirkhoffGlobalSection.HessMono

open BirkhoffGlobalSection

private theorem solution (μ c₀ c : ℝ) (hμ1 : μ < 1) (hc : c₀ ≤ c)
    (h : HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c₀) (leftEnergyComponent μ c₀)) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) :=
  BirkhoffGlobalSection.HessMono.mono_aux μ c₀ c hμ1 hc h

end

namespace BirkhoffGlobalSection

/-- Convexity of the selected Levi-Civita component persists when the energy is lowered: if the
Levi-Civita Hamiltonian at `(μ, c₀)` has positive tangential Hessian along the selected component, then so
does the one at `(μ, c)` for every `c ≥ c₀`. -/
theorem positive_tangential_hessian_mono (μ c₀ c : ℝ) (hμ1 : μ < 1) (hc : c₀ ≤ c)
    (h : HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c₀) (leftEnergyComponent μ c₀)) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  first
  | exact _root_.solution μ c₀ c hμ1 hc h
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
