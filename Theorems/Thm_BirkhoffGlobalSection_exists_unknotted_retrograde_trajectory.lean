import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace BirkhoffGlobalSection

/-- An unknotted retrograde orbit. Below the first critical value there is a geometric Birkhoff
retrograde trajectory whose closed double lift is an unknot with self-linking number `-1`. The knot
invariants are those of periodic orbits on strictly star-shaped levels `{H = 1}` in the coordinates
`(q₁, p₁, q₂, p₂) = (w₁, z₁, w₂, z₂)`; they are stated for every such `H` whose level is the selected
Levi-Civita component and every prime periodic orbit `P` with the same image as the double lift. -/
theorem exists_unknotted_retrograde_trajectory (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      ∀ H : HryniewiczCriterion.R4 → ℝ, HryniewiczCriterion.IsStrictlyStarShapedLevel H →
        (∀ s : Phase, H ![s 2, s 0, s 3, s 1] = 1 ↔ s ∈ leftEnergyComponent μ c) →
        ∀ P : HryniewiczCriterion.PeriodicOrbit H, P.IsPrime →
          P.image = (fun s : Phase => ![s 2, s 0, s 3, s 1]) ''
            orbitSet (antipodalTrajectoryDoubleLift φ hanti δ) →
          HryniewiczCriterion.IsUnknotted H P ∧
            HryniewiczCriterion.HasSelfLinkingNumber H P (-1) := by sorry

end BirkhoffGlobalSection
