import Mathlib
import Theorems.Thm_Function_Periodic_exists_contDiff_nonneg_hessian_pos

section


open Filter Topology Set
open scoped ContDiff

namespace Function.Periodic

private theorem exists_contDiff_integral_fderiv_pos_aux {n : ℕ} {γ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ T) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hinj : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t = t₀ + k * T) (hd : deriv γ t₀ ≠ 0)
    {F : Set (Fin n → ℝ)} (hF : IsClosed F) (hx : γ t₀ ∉ F)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (hvt : v t₀ ∉ Submodule.span ℝ {deriv γ t₀}) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ t, g (γ t) = 0) ∧ (∀ y ∈ F, g y = 0) ∧
      0 < ∫ t in (0 : ℝ)..T, fderiv ℝ g (γ t) (v t) := by
  obtain ⟨g₀, s0, c0, p0, z0, f0, h0⟩ := hper.exists_contDiff_nonneg_hessian_pos hT hγ hinj hd hF hx
  set w := v t₀ with hw
  have s1 : ContDiff ℝ ∞ (fderiv ℝ g₀) := s0.fderiv_right le_rfl
  have s2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g₀)) := s1.fderiv_right le_rfl
  set G : (Fin n → ℝ) → ℝ := fun y => fderiv ℝ g₀ y w with hG
  have sG : ContDiff ℝ ∞ G := s1.clm_apply contDiff_const
  have hGd : ∀ y u, fderiv ℝ G y u = fderiv ℝ (fderiv ℝ g₀) y u w := fun y u => by
    have := ((s1.differentiable (by simp) y).hasFDerivAt.clm_apply (hasFDerivAt_const w y)).fderiv
    simp only [hG]; rw [this]; simp
  have crit : ∀ y, g₀ y = 0 → G y = 0 := fun y hy => by
    have hm : IsLocalMin g₀ y := Eventually.of_forall fun z => by rw [hy]; exact p0 z
    simp [hG, hm.fderiv_eq_zero]
  set φ : ℝ → ℝ := fun t => fderiv ℝ G (γ t) (v t) with hφ
  have cφ : Continuous φ :=
    ((sG.continuous_fderiv (by simp)).comp hγ.continuous).clm_apply hv
  have φ0 : 0 < φ t₀ := by simp only [hφ, hGd]; exact h0 _ hvt
  obtain ⟨η, hη, hηp⟩ := Metric.eventually_nhds_iff.1 (cφ.continuousAt.eventually (lt_mem_nhds φ0))
  set K := γ '' (Icc 0 T \ Metric.ball t₀ η) with hK
  have cK : IsCompact K := (isCompact_Icc.diff Metric.isOpen_ball).image hγ.continuous
  have nK : γ t₀ ∉ K := by
    rintro ⟨t, ⟨ht, hb⟩, he⟩
    obtain ⟨k, hk⟩ := hinj t he
    have k1 : (k : ℝ) * T < 1 * T := by linarith [ht.2, ht₀.1]
    have k2 : (-1 : ℝ) * T < k * T := by linarith [ht.1, ht₀.2]
    have k3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right k1 hT.le
    have k4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right k2 hT.le
    have k5 : k < 1 := by exact_mod_cast k3
    have k6 : -1 < k := by exact_mod_cast k4
    have : k = 0 := by omega
    rw [this] at hk
    apply hb; rw [hk]; simp [hη]
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 cK.isClosed.isOpen_compl _ nK
  let β : ContDiffBump (γ t₀) := ⟨r / 2, r, by linarith, by linarith⟩
  have sβ : ContDiff ℝ ∞ β := β.contDiff
  have hgd : ∀ t, fderiv ℝ (fun y => β y * G y) (γ t) (v t) = β (γ t) * φ t := fun t => by
    have := ((sβ.differentiable (by simp) (γ t)).hasFDerivAt.mul
      (sG.differentiable (by simp) (γ t)).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun y => β y * G y) (γ t) = _ := this
    rw [h2]
    simp [crit _ (z0 t), hφ]
  refine ⟨fun y => β y * G y, sβ.mul sG, β.hasCompactSupport.mul_right,
    fun t => by simp [crit _ (z0 t)], fun y hy => by simp [crit _ (f0 y hy)], ?_⟩
  simp only [hgd]
  refine intervalIntegral.integral_pos hT
    ((sβ.continuous.comp hγ.continuous).mul cφ).continuousOn (fun t ht => ?_)
    ⟨t₀, Ioo_subset_Icc_self ht₀, ?_⟩
  · by_cases hb : t ∈ Metric.ball t₀ η
    · exact mul_nonneg β.nonneg (hηp hb).le
    · have : γ t ∈ K := ⟨t, ⟨Ioc_subset_Icc_self ht, hb⟩, rfl⟩
      have h3 : β (γ t) = 0 := by
        refine β.zero_of_le_dist ?_
        by_contra hc
        exact hrK (Metric.mem_ball.2 (not_le.1 hc)) this
      rw [h3, zero_mul]
  · have : β (γ t₀) = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    rw [this, one_mul]; exact φ0

end Function.Periodic

open Function Function.Periodic

private theorem solution {n : ℕ} {γ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ T) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hinj : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t = t₀ + k * T) (hd : deriv γ t₀ ≠ 0)
    {F : Set (Fin n → ℝ)} (hF : IsClosed F) (hx : γ t₀ ∉ F)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (hvt : v t₀ ∉ Submodule.span ℝ {deriv γ t₀}) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ t, g (γ t) = 0) ∧ (∀ y ∈ F, g y = 0) ∧
      0 < ∫ t in (0 : ℝ)..T, fderiv ℝ g (γ t) (v t) :=
  exists_contDiff_integral_fderiv_pos_aux hT hγ hper ht₀ hinj hd hF hx hv hvt

end

open Filter Topology Set
open scoped ContDiff

namespace Function.Periodic

/-- Let `γ` be a smooth `T`-periodic curve in `ℝⁿ`, immersed at `t₀ ∈ (0, T)` and passing through `γ t₀` only
at the times `t₀ + kT`; let `F` be a closed set not containing `γ t₀` and `v` a continuous vector field along
`γ` that is not tangent to `γ` at `t₀`. There is a smooth compactly supported function `g` that vanishes on
the curve and on `F` with `∫₀ᵀ dg(γ t)(v t) dt > 0`. -/
theorem exists_contDiff_integral_fderiv_pos {n : ℕ} {γ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ T) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hinj : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t = t₀ + k * T) (hd : deriv γ t₀ ≠ 0)
    {F : Set (Fin n → ℝ)} (hF : IsClosed F) (hx : γ t₀ ∉ F)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (hvt : v t₀ ∉ Submodule.span ℝ {deriv γ t₀}) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ t, g (γ t) = 0) ∧ (∀ y ∈ F, g y = 0) ∧
      0 < ∫ t in (0 : ℝ)..T, fderiv ℝ g (γ t) (v t) := by
  first
  | exact _root_.solution hT hγ hper ht₀ hinj hd hF hx hv hvt
  | (apply _root_.solution <;> assumption)

end Function.Periodic
