import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `f : X × E → F` be `C^∞`. Then `g(x, a) = ∫₀¹ D₂f(x, θa) dθ` is `C^∞` and
`f(x, a) = f(x, 0) + g(x, a) a` for all `(x, a)`. -/
theorem hadamard_integral_fderiv {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : X × E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : X × E => ∫ θ in (0 : ℝ)..1, fderiv ℝ (fun a => f (p.1, a)) (θ • p.2)) ∧
      ∀ p : X × E, f p = f (p.1, 0) +
        (∫ θ in (0 : ℝ)..1, fderiv ℝ (fun a => f (p.1, a)) (θ • p.2)) p.2 := by
  sorry

end FiniteEnergyPlane
