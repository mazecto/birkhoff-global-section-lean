import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Definitions.Def_BirkhoffGlobalSection_LiftedRationalPage
import Theorems.Thm_BirkhoffGlobalSection_rational_global_section_heavy_critical_strip
import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Theorems.Thm_BirkhoffGlobalSection_exists_rational_global_section_of_dynamically_convex
import Theorems.Thm_BirkhoffGlobalSection_left_component_dynamically_convex_of_half_le
import Theorems.Thm_BirkhoffGlobalSection_left_component_dynamically_convex_heavy_away_from_critical

section




namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOD_main
section
open Set Filter Topology Real
open scoped ContDiff

private theorem exists_section_heavy_strip {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      RationalDiskLikeGlobalSurfaceOfSection φ hanti (antipodalTrajectoryDoubleLift φ hanti δ) :=
  rational_global_section_heavy_critical_strip μ c hμ0 hμ hc hc2 φ hφ hanti

end

-- part KOD_goal
section

/-- Statement of `birkhoff_retrograde_global_section`: every subcritical energy, every mass ratio. -/
private theorem retrograde_global_section (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      RationalDiskLikeGlobalSurfaceOfSection φ hanti (antipodalTrajectoryDoubleLift φ hanti δ) := by
  rcases le_total (1 / 2) μ with h | h
  · exact exists_rational_global_section_of_dynamically_convex μ c hμ0 hμ1 hc (left_component_dynamically_convex_of_half_le μ c h hμ1 hc) φ hφ hanti
  rcases le_or_gt (1 / 50 - firstCriticalValue μ) c with h2 | h2
  · exact exists_rational_global_section_of_dynamically_convex μ c hμ0 hμ1 hc
      (left_component_dynamically_convex_heavy_away_from_critical μ c hμ0 h h2) φ hφ hanti
  · exact exists_section_heavy_strip hμ0 h hc h2 φ hφ hanti

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ,
      IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
        RationalDiskLikeGlobalSurfaceOfSection φ hanti
          (antipodalTrajectoryDoubleLift φ hanti δ) :=
  LaunchBound.retrograde_global_section μ c hμ0 hμ1 hc φ hφ hanti

end

namespace BirkhoffGlobalSection

/-- An existential, labeled-primary formulation of Birkhoff's retrograde-orbit
global-section problem. The rational page and all return conditions are stated
in the antipodal quotient, using a smooth Levi-Civita lift. -/
theorem birkhoff_retrograde_global_section (μ c : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ,
      IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
        RationalDiskLikeGlobalSurfaceOfSection φ hanti
          (antipodalTrajectoryDoubleLift φ hanti δ) := by
  first
  | exact _root_.solution μ c hμ0 hμ1 hc φ hφ hanti
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
