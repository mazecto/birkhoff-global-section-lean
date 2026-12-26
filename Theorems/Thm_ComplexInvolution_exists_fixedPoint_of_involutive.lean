import Mathlib

section


set_option autoImplicit false

namespace ComplexInvolution

open Complex

private theorem exists_fixedPoint_of_involutive_aux (h : ℂ → ℂ) (hc : Continuous h) (hi : ∀ z, h (h z) = z) : ∃ z, h z = z := by
  by_contra hne
  push_neg at hne
  have hf : Continuous fun z => h z - z := hc.sub continuous_id
  have h0 : ∀ z, h z - z ≠ 0 := fun z => sub_ne_zero.2 (hne z)
  obtain ⟨G, hG, hGe⟩ : ∃ G : ℂ → ℂ, Continuous G ∧ ∀ z, exp (G z) = h z - z := by
    let f : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨h z - z, h0 z⟩, by fun_prop⟩
    obtain ⟨e₀, he₀⟩ : ∃ e₀, exp e₀ = h 0 - 0 := ⟨log (h 0 - 0), exp_log (h0 0)⟩
    obtain ⟨F, hF, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 e₀ (Subtype.ext he₀)
    exact ⟨F, F.continuous, fun z => congrArg Subtype.val (congrFun hF.2 z)⟩
  have key : ∀ z, ∃ n : ℤ, (G (h z) - G z) / (Real.pi * I) = (2 * n + 1 : ℤ) := by
    intro z
    have h1 : exp (G (h z)) = exp (G z + Real.pi * I) := by
      rw [Complex.exp_add, exp_pi_mul_I, hGe, hGe, hi]; ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have hp : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
    rw [div_eq_iff hp, hn]; push_cast; ring
  choose n hn using key
  have hnc : Continuous n := by
    have h1 : Continuous fun z => ((n z : ℤ) : ℝ) := by
      have h2 : Continuous fun z => (((G (h z) - G z) / (Real.pi * I)).re - 1) / 2 :=
        ((Complex.continuous_re.comp (((hG.comp hc).sub hG).div_const _)).sub continuous_const).div_const _
      refine h2.congr fun z => ?_
      rw [hn, Complex.intCast_re]; push_cast; ring
    exact Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 h1
  have h2 : n (h 0) = n 0 := PreconnectedSpace.constant inferInstance hnc
  have h3 := hn 0
  have h4 := hn (h 0)
  rw [hi, h2] at h4
  have h5 : (0 : ℂ) = ((2 * n 0 + 1 : ℤ) : ℂ) + ((2 * n 0 + 1 : ℤ) : ℂ) := by
    rw [← h3]; nth_rw 2 [h3]; rw [← h4]; ring
  have h6 : (0 : ℤ) = (2 * n 0 + 1) + (2 * n 0 + 1) := by exact_mod_cast h5
  omega

end ComplexInvolution

open ComplexInvolution

open Complex

private theorem solution (h : ℂ → ℂ) (hc : Continuous h) (hi : ∀ z, h (h z) = z) : ∃ z, h z = z :=
  exists_fixedPoint_of_involutive_aux h hc hi

end

set_option autoImplicit false

namespace ComplexInvolution

open Complex

/-- A continuous involution of the plane has a fixed point. -/
theorem exists_fixedPoint_of_involutive (h : ℂ → ℂ) (hc : Continuous h) (hi : ∀ z, h (h z) = z) : ∃ z, h z = z := by
  first
  | exact _root_.solution h hc hi
  | (apply _root_.solution <;> assumption)

end ComplexInvolution
