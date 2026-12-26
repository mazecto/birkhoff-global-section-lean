import Definitions.Def_BirkhoffGlobalSection
import Mathlib.Topology.CompactOpen

namespace BirkhoffGlobalSection

/-- A continuous antipodally equivariant flow descends to a jointly continuous
real action on the free invariant antipodal quotient. -/
theorem antipodal_quotient_dynamics_continuous {μ c : ℝ}
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (hinv : IsAntipodallyInvariantComponent μ c)
    (hfree : IsAntipodallyFreeComponent μ c) :
    IsContinuousQuotientDynamics φ hanti := by sorry

end BirkhoffGlobalSection
