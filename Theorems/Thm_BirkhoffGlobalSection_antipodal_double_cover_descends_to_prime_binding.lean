import Definitions.Def_BirkhoffGlobalSection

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
    IsPrimeQuotientBinding φ hanti γ := by sorry

end BirkhoffGlobalSection
