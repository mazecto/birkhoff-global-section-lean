import Definitions.Def_CauchyRiemannIndex_Setting
import Definitions.Def_ConleyZehnder_Setting

namespace CauchyRiemannIndex

open Matrix

/-- A loop in `Sp(2n + 2)` based at `Id` that fixes the basis vector `e = q_{n+1}` is homotopic,
through loops in `Sp(2n + 2)` based at `Id`, to a loop `B' ⋄ Id` with `B'` a loop in `Sp(2n)`
based at `Id`. -/
theorem symplecticLoop_fixing_vector_homotopic_diamond (n : ℕ)
    (B : C(unitInterval, Mat (n + 1))) (hs : ∀ t, IsSymplectic (B t)) (h0 : B 0 = 1)
    (h1 : B 1 = 1)
    (he : ∀ t, B t *ᵥ Pi.single (Sum.inl (Fin.last n)) 1 = Pi.single (Sum.inl (Fin.last n)) 1) :
    ∃ B' : C(unitInterval, Mat n), (∀ t, IsSymplectic (B' t)) ∧ B' 0 = 1 ∧ B' 1 = 1 ∧
      ∃ Φ : C(unitInterval × unitInterval, Mat (n + 1)), (∀ t, Φ (0, t) = B t) ∧
        (∀ t, Φ (1, t) = ConleyZehnder.diamond (B' t) (1 : Mat 1)) ∧
        (∀ s t, IsSymplectic (Φ (s, t))) ∧ (∀ s, Φ (s, 0) = 1) ∧ ∀ s, Φ (s, 1) = 1 := by sorry

end CauchyRiemannIndex
