import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_FiniteEnergyPlane_even_level_symmetry
import Theorems.Thm_FiniteEnergyPlane_xiCoordC_neg_of_even
import Theorems.Thm_FiniteEnergyPlane_isAsymptoticEigen_apply_ne_zero
import Theorems.Thm_FiniteEnergyPlane_exists_reebFlow
import Mathlib

section


set_option autoImplicit false

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff Real

private theorem T116E.wind {f : ℝ → ℂ} {k : ℤ} (h : HasLoopWind f k) (hf : ∀ t, f (t + 1 / 2) = f t) : Even k := by
  obtain ⟨hc, -, h0, θ, hθ, h1, h2⟩ := h
  have key : ∀ t, ∃ n : ℤ, θ (t + 1 / 2) - θ t = 2 * π * n := by
    intro t
    have a := h1 (t + 1 / 2)
    rw [hf] at a
    have b := (h1 t).symm.trans a
    have hn : (‖f t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h0 t)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hn b).symm
    refine ⟨n, ?_⟩
    have : ((θ (t + 1 / 2) : ℂ)) = θ t + 2 * π * n := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]; ring
    have h3 : θ (t + 1 / 2) = θ t + 2 * π * n := by exact_mod_cast this
    rw [h3]; ring
  choose n hn using key
  have hnc : Continuous n := by
    have h3 : Continuous fun t => ((n t : ℤ) : ℝ) := by
      have h4 : Continuous fun t => (θ (t + 1 / 2) - θ t) / (2 * π) := by fun_prop
      refine h4.congr fun t => ?_
      rw [hn]; field_simp
    exact Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 h3
  have h3 : n (0 + 1 / 2) = n 0 := PreconnectedSpace.constant inferInstance hnc
  have h4 := hn 0
  have h5 := hn (0 + 1 / 2)
  rw [h3] at h5
  norm_num at h4 h5
  refine ⟨n 0, ?_⟩
  have h6 : 2 * π * (k : ℝ) = 2 * π * ((n 0 + n 0 : ℤ) : ℝ) := by rw [← h2]; push_cast; linarith
  exact_mod_cast mul_left_cancel₀ (by positivity) h6

private theorem neg_apply_add_half_ne_smul_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (he : ∀ x, H (-x) = H x) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (hJe : ∀ x, J (-x) = J x) (P : ReebOrbit H) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t) (μ : ℝ)
    (v : ℝ → V 1) (hv : IsAsymptoticEigen J P μ v) (k : ℤ) (hk : Odd k) (hw : HasXiLoopWind P v k)
    (t c : ℝ) (hc : 0 < c) : -v (t + 1 / 2) ≠ c • v t := by
  obtain ⟨-, -, -, -, -, -, sR, sξ⟩ := even_level_symmetry H he
  have hx : ∀ t, P.x (P.T * (t + 1 / 2)) = -P.x (P.T * t) := fun t => by rw [← hs]; congr 1; ring
  have dR : ∀ x, fderiv ℝ (reeb H) (-x) = fderiv ℝ (reeb H) x := by
    intro x
    have h2 := (ContinuousLinearEquiv.neg ℝ (M := V 1)).comp_right_fderiv (f := reeb H) (x := x)
    rw [show reeb H ∘ (ContinuousLinearEquiv.neg ℝ (M := V 1)) = fun x => -reeb H x from funext sR, fderiv_fun_neg] at h2
    ext w : 1
    have h3 := congrArg (fun A : V 1 →L[ℝ] V 1 => A w) h2
    simp at h3
    exact h3.symm
  intro h0
  obtain ⟨⟨v1, v2, v3⟩, -, v4⟩ := id hv
  have vd : ∀ t, HasDerivAt v (deriv v t) t := fun t => (v1.differentiable (by simp) t).hasDerivAt
  let η : ℝ → V 1 := fun t => -v (t + 1 / 2) - c • v t
  have ηd : ∀ t, HasDerivAt η (-deriv v (t + 1 / 2) - c • deriv v t) t := fun t =>
    ((vd (t + 1 / 2)).comp_add_const t (1 / 2)).neg.sub ((vd t).const_smul c)
  have hη : ∀ t, η t = 0 := by
    by_contra hne
    push_neg at hne
    have hE : IsAsymptoticEigen J P μ η := by
      refine ⟨⟨?_, fun t => ?_, fun t => ?_⟩, hne, fun t => ?_⟩
      · exact ((v1.comp (contDiff_id.add contDiff_const)).neg).sub (v1.const_smul c)
      · simp only [η]; rw [v2 t, show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring, v2]
      · have a := (sξ _ _).1 (show IsInXi H (-P.x (P.T * t)) (-(-v (t + 1 / 2))) by rw [neg_neg, ← hx]; exact v3 _)
        have b := v3 t
        have lc : ∀ x v : V 1, liouvilleCLM x v = liouville x v := fun x v => by
          simp [liouvilleCLM, liouville, omega0, dot, Fin.sum_univ_four]; ring
        constructor
        · rw [← lc]; simp only [η]; rw [map_sub, map_smul, lc, lc, a.1, b.1]; simp
        · simp only [η]; rw [map_sub, map_smul, a.2, b.2]; simp
      · have a := v4 (t + 1 / 2)
        have b := v4 t
        simp only [asympOp] at a b ⊢
        rw [hx, dR, hJe] at a
        rw [(ηd t).deriv]
        have e1 : -(-deriv v (t + 1 / 2) - c • deriv v t) + P.T • (fderiv ℝ (reeb H) (P.x (P.T * t))) (η t) =
            -(-deriv v (t + 1 / 2) + P.T • (fderiv ℝ (reeb H) (P.x (P.T * t))) (v (t + 1 / 2))) -
              c • (-deriv v t + P.T • (fderiv ℝ (reeb H) (P.x (P.T * t))) (v t)) := by
          simp only [η, map_sub, map_neg, map_smul]; module
        rw [e1, map_sub, map_neg, map_smul, a, b]
        simp only [η]; module
    refine isAsymptoticEigen_apply_ne_zero H hH J hJ P μ η hE t ?_
    simp only [η]; rw [h0, sub_self]
  have h1 : ∀ t, v (t + 1 / 2) = -(c • v t) := fun t => by
    have := sub_eq_zero.1 (hη t); rw [← this, neg_neg]
  have h2 : (c * c) • v 0 = v 0 := by
    have a := h1 (0 + 1 / 2)
    rw [h1 0, show (0 : ℝ) + 1 / 2 + 1 / 2 = 0 + 1 by norm_num, v2] at a
    rw [mul_smul]; nth_rw 2 [a]; module
  have hv0 := isAsymptoticEigen_apply_ne_zero H hH J hJ P μ v hv 0
  have h3 : c = 1 := by
    have h4 : (c * c - 1) • v 0 = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    have h5 := (smul_eq_zero.1 h4).resolve_right hv0
    nlinarith
  subst h3
  refine (Int.not_even_iff_odd.2 hk) (T116E.wind hw fun t => ?_)
  rw [hx, h1, one_smul, xiCoordC_neg_of_even H he]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (he : ∀ x, H (-x) = H x) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (hJe : ∀ x, J (-x) = J x) (P : ReebOrbit H) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t) (μ : ℝ)
    (v : ℝ → V 1) (hv : IsAsymptoticEigen J P μ v) (k : ℤ) (hk : Odd k) (hw : HasXiLoopWind P v k)
    (t c : ℝ) (hc : 0 < c) : -v (t + 1 / 2) ≠ c • v t :=
  neg_apply_add_half_ne_smul_aux H hH he J hJ hJe P hs μ v hv k hk hw t c hc

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `H` be even with strictly star-shaped level, `J (-x) = J x`, and let `P` be a periodic Reeb orbit with `x(t + T/2) = -x(t)`. If `v` is an eigenvector of the asymptotic operator of `P` with odd winding number in the global frame, then `-v(t + 1/2)` is never a positive multiple of `v(t)`. -/
theorem neg_apply_add_half_ne_smul_of_even (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (he : ∀ x, H (-x) = H x) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (hJe : ∀ x, J (-x) = J x) (P : ReebOrbit H) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t) (μ : ℝ)
    (v : ℝ → V 1) (hv : IsAsymptoticEigen J P μ v) (k : ℤ) (hk : Odd k) (hw : HasXiLoopWind P v k)
    (t c : ℝ) (hc : 0 < c) : -v (t + 1 / 2) ≠ c • v t := by
  first
  | exact _root_.solution H hH he J hJ hJe P hs μ v hv k hk hw t c hc
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
