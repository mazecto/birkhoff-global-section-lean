import Definitions.Def_BirkhoffGlobalSection
import Mathlib

section


open BirkhoffGlobalSection

private theorem solution {μ c : ℝ}
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (hinv : IsAntipodallyInvariantComponent μ c)
    (hfree : IsAntipodallyFreeComponent μ c)
    (γ : PeriodicOrbit φ)
    (hdouble : IsAntipodalDoubleCover φ γ) :
    IsPrimeQuotientBinding φ hanti γ := by
  obtain ⟨hsimple, hhalf⟩ := hdouble
  have key : ∀ (t : ℝ) (s : LeftEnergyState μ c),
      quotientTimeMap φ hanti t (toAntipodalQuotient s)
        = toAntipodalQuotient ((φ t s : LeftEnergyState μ c)) := fun _ _ => rfl
  have hP : 0 < γ.period := γ.period_pos
  refine ⟨?_, ?_⟩
  · rw [key]
    have hsound :
        ((φ (γ.period / 2) γ.point : LeftEnergyState μ c) : Phase)
            = (γ.point : Phase) ∨
          ((φ (γ.period / 2) γ.point : LeftEnergyState μ c) : Phase)
            = -((γ.point : LeftEnergyState μ c) : Phase) := Or.inr hhalf
    exact Quotient.sound hsound
  · intro t ht0 hlt hcontra
    rw [key] at hcontra
    have hrel :
        ((φ t γ.point : LeftEnergyState μ c) : Phase) = (γ.point : Phase) ∨
          ((φ t γ.point : LeftEnergyState μ c) : Phase)
            = -((γ.point : LeftEnergyState μ c) : Phase) :=
      Quotient.exact hcontra
    rcases hrel with hc | hc
    · exact hsimple t ht0 (by linarith) (Subtype.ext hc)
    · have hstep :
          ((φ t (φ t γ.point) : LeftEnergyState μ c) : Phase)
            = -((φ t γ.point : LeftEnergyState μ c) : Phase) :=
        hanti t γ.point (φ t γ.point) hc
      have h2 : ((φ (t + t) γ.point : LeftEnergyState μ c) : Phase)
          = (γ.point : Phase) := by
        rw [φ.map_add, hstep, hc, neg_neg]
      exact hsimple (t + t) (by linarith) (by linarith) (Subtype.ext h2)

end

namespace BirkhoffGlobalSection

/-- On a free invariant antipodal component, a least-period lifted orbit whose
half-period point is antipodal descends to a prime quotient binding. -/
theorem antipodal_double_cover_descends_to_prime_binding {μ c : ℝ}
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (hinv : IsAntipodallyInvariantComponent μ c)
    (hfree : IsAntipodallyFreeComponent μ c)
    (γ : PeriodicOrbit φ)
    (hdouble : IsAntipodalDoubleCover φ γ) :
    IsPrimeQuotientBinding φ hanti γ := by
  first
  | exact _root_.solution φ hanti hinv hfree γ hdouble
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
