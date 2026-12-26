import Definitions.Def_BirkhoffGlobalSection_LiftedRationalPage

namespace BirkhoffGlobalSection

/-- Descent of a smooth lifted rational two-disk, including its two-sided
return property, through the free invariant antipodal cover. -/
theorem lifted_rational_page_descends {μ c : ℝ} (φ : Flow ℝ (LeftEnergyState μ c))
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (hinv : IsAntipodallyInvariantComponent μ c)
    (hfree : IsAntipodallyFreeComponent μ c)
    (γ : PeriodicOrbit φ) (hdouble : IsAntipodalDoubleCover φ γ)
    (P : LiftedRationalPage φ γ) :
    RationalDiskLikeGlobalSurfaceOfSection φ hanti γ := by sorry

end BirkhoffGlobalSection
