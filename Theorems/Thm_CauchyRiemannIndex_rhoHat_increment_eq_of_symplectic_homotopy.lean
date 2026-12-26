import Definitions.Def_CauchyRiemannIndex_Setting
import Theorems.Thm_ConleyZehnder_rhoHat_path_continuous
import Theorems.Thm_ConleyZehnder_argLift_increment_eq_of_homotopy

section


open Matrix

namespace CRLRho

variable {n : ℕ}

private lemma continuous_complexLinearDet : Continuous (CauchyRiemannIndex.complexLinearDet (n := n)) := by
  unfold CauchyRiemannIndex.complexLinearDet CauchyRiemannIndex.complexLinearPart
  apply Continuous.matrix_det
  have h1 : Continuous fun A : CauchyRiemannIndex.Mat n =>
      (1 / 2 : ℝ) • (A - CauchyRiemannIndex.J₀ n * A * CauchyRiemannIndex.J₀ n) := by fun_prop
  have h11 : Continuous fun A : CauchyRiemannIndex.Mat n =>
      (((1 / 2 : ℝ) • (A - CauchyRiemannIndex.J₀ n * A * CauchyRiemannIndex.J₀ n)).toBlocks₁₁).map
        (fun x : ℝ => (x : ℂ)) :=
    (h1.matrix_submatrix Sum.inl Sum.inl).matrix_map Complex.continuous_ofReal
  have h21 : Continuous fun A : CauchyRiemannIndex.Mat n =>
      (((1 / 2 : ℝ) • (A - CauchyRiemannIndex.J₀ n * A * CauchyRiemannIndex.J₀ n)).toBlocks₂₁).map
        (fun x : ℝ => (x : ℂ)) :=
    (h1.matrix_submatrix Sum.inr Sum.inl).matrix_map Complex.continuous_ofReal
  exact h11.add (h21.const_smul Complex.I)

private lemma complexLinearDet_ne_zero {A : CauchyRiemannIndex.Mat n}
    (hA : CauchyRiemannIndex.IsSymplectic A) : CauchyRiemannIndex.complexLinearDet A ≠ 0 := by
  have h := (ConleyZehnder.rhoHat_path_continuous (ContinuousMap.const unitInterval A)
    (fun _ => hA)).2 0
  intro h0
  simp only [ContinuousMap.const_apply] at h
  change ‖CauchyRiemannIndex.rhoHat A‖ = 1 at h
  simp [CauchyRiemannIndex.rhoHat, h0] at h

end CRLRho

namespace CauchyRiemannIndex

open CRLRho

private theorem rhoHat_increment_eq_of_symplectic_homotopy_aux {n : ℕ}
    (Φ : C(unitInterval × unitInterval, Mat n)) (hs : ∀ p, IsSymplectic (Φ p))
    (h0 : ∀ s, Φ (s, 0) = Φ (0, 0)) (h1 : ∀ s, Φ (s, 1) = Φ (0, 1)) (θ θ' : unitInterval → ℝ)
    (hθ : IsArgLift (fun t => rhoHat (Φ (0, t))) θ)
    (hθ' : IsArgLift (fun t => rhoHat (Φ (1, t))) θ') :
    θ 1 - θ 0 = θ' 1 - θ' 0 := by
  have hd : Continuous fun p => complexLinearDet (Φ p) :=
    continuous_complexLinearDet.comp Φ.continuous
  have hc : Continuous fun p => rhoHat (Φ p) := by
    unfold rhoHat
    refine hd.div (Complex.continuous_ofReal.comp hd.norm) fun p => ?_
    exact_mod_cast norm_ne_zero_iff.2 (complexLinearDet_ne_zero (hs p))
  have hn : ∀ p, ‖rhoHat (Φ p)‖ = 1 := fun p => by
    unfold rhoHat
    have := complexLinearDet_ne_zero (hs p)
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 this)]
  exact ConleyZehnder.argLift_increment_eq_of_homotopy ⟨fun p => rhoHat (Φ p), hc⟩ hn
    (fun s => by simp only [ContinuousMap.coe_mk]; rw [h0]) (fun s => by
      simp only [ContinuousMap.coe_mk]; rw [h1]) θ θ' hθ hθ'

end CauchyRiemannIndex

open CauchyRiemannIndex in
private theorem solution {n : ℕ}
    (Φ : C(unitInterval × unitInterval, Mat n)) (hs : ∀ p, IsSymplectic (Φ p))
    (h0 : ∀ s, Φ (s, 0) = Φ (0, 0)) (h1 : ∀ s, Φ (s, 1) = Φ (0, 1)) (θ θ' : unitInterval → ℝ)
    (hθ : IsArgLift (fun t => rhoHat (Φ (0, t))) θ)
    (hθ' : IsArgLift (fun t => rhoHat (Φ (1, t))) θ') :
    θ 1 - θ 0 = θ' 1 - θ' 0 :=
  CauchyRiemannIndex.rhoHat_increment_eq_of_symplectic_homotopy_aux Φ hs h0 h1 θ θ' hθ hθ'

end

namespace CauchyRiemannIndex

open Matrix

/-- The total change of a continuous argument of `ρ̂` along a path of symplectic matrices is
unchanged under homotopies of symplectic paths with fixed end points. -/
theorem rhoHat_increment_eq_of_symplectic_homotopy {n : ℕ}
    (Φ : C(unitInterval × unitInterval, Mat n)) (hs : ∀ p, IsSymplectic (Φ p))
    (h0 : ∀ s, Φ (s, 0) = Φ (0, 0)) (h1 : ∀ s, Φ (s, 1) = Φ (0, 1)) (θ θ' : unitInterval → ℝ)
    (hθ : IsArgLift (fun t => rhoHat (Φ (0, t))) θ)
    (hθ' : IsArgLift (fun t => rhoHat (Φ (1, t))) θ') :
    θ 1 - θ 0 = θ' 1 - θ' 0 := by
  first
  | exact _root_.solution Φ hs h0 h1 θ θ' hθ hθ'
  | (apply _root_.solution <;> assumption)

end CauchyRiemannIndex
