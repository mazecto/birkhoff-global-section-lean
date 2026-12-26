import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

open scoped ContDiff

/-- A smooth lift of a rational two-disk page. The only antipodal identifications
occur at opposite boundary parameters. Return times are recorded upstairs to
either lift of the page, so this data does not presuppose quotient dynamics.

This is the cover-level page data needed to transport the single-page consequence
of Liu--Salomão, Theorem 1.16(ii), to the Levi-Civita model. Existence of this data,
including its model and time-change transport, is a separate theorem obligation. -/
structure LiftedRationalPage {μ c : ℝ}
    (φ : Flow ℝ (LeftEnergyState μ c)) (γ : PeriodicOrbit φ) where
  page : Plane → Phase
  mapsTo : ∀ u ∈ closedUnitDisk, page u ∈ leftEnergyComponent μ c
  smooth : ∀ u ∈ closedUnitDisk, ContDiffAt ℝ ∞ page u
  injective : Set.InjOn page closedUnitDisk
  immersion : ∀ u ∈ closedUnitDisk, Function.Injective (fderiv ℝ page u)
  transverse : ∀ u ∈ openUnitDisk,
    hamiltonianVectorField (leviCivitaHamiltonian μ c) (page u) ∉
      Set.range (fderiv ℝ page u)
  boundary : page '' unitCircle = orbitSet γ
  antipodal_fibers : ∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk,
    (page u = -page v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u)
  returns : ∀ s : LeftEnergyState μ c, (s : Phase) ∉ orbitSet γ →
    (∀ R : ℝ, ∃ t : ℝ, R < t ∧ ∃ u ∈ openUnitDisk,
      ((φ t s : LeftEnergyState μ c) : Phase) = page u ∨
      ((φ t s : LeftEnergyState μ c) : Phase) = -page u) ∧
    (∀ R : ℝ, ∃ t : ℝ, t < R ∧ ∃ u ∈ openUnitDisk,
      ((φ t s : LeftEnergyState μ c) : Phase) = page u ∨
      ((φ t s : LeftEnergyState μ c) : Phase) = -page u)

end BirkhoffGlobalSection
