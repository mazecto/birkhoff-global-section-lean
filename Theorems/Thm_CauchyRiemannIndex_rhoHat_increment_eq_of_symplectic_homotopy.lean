import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- The total change of a continuous argument of `ρ̂` along a path of symplectic matrices is
unchanged under homotopies of symplectic paths with fixed end points. -/
theorem rhoHat_increment_eq_of_symplectic_homotopy {n : ℕ}
    (Φ : C(unitInterval × unitInterval, Mat n)) (hs : ∀ p, IsSymplectic (Φ p))
    (h0 : ∀ s, Φ (s, 0) = Φ (0, 0)) (h1 : ∀ s, Φ (s, 1) = Φ (0, 1)) (θ θ' : unitInterval → ℝ)
    (hθ : IsArgLift (fun t => rhoHat (Φ (0, t))) θ)
    (hθ' : IsArgLift (fun t => rhoHat (Φ (1, t))) θ') :
    θ 1 - θ 0 = θ' 1 - θ' 0 := by sorry

end CauchyRiemannIndex
