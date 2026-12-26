import Theorems.Thm_BirkhoffGlobalSection_birkhoff_retrograde_global_section

/-!
The main theorem, restated so that it can be read here, and the axioms its proof uses.
The definitions are in `Definitions/Def_BirkhoffGlobalSection.lean`.
-/

open BirkhoffGlobalSection

example (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ,
      IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
        RationalDiskLikeGlobalSurfaceOfSection φ hanti (antipodalTrajectoryDoubleLift φ hanti δ) :=
  birkhoff_retrograde_global_section μ c hμ0 hμ1 hc φ hφ hanti

/--
info: 'BirkhoffGlobalSection.birkhoff_retrograde_global_section' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms birkhoff_retrograde_global_section
