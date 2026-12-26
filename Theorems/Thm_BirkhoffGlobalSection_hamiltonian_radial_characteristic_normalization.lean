import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
open BirkhoffGlobalSection

theorem BirkhoffGlobalSection.hamiltonian_radial_characteristic_normalization (F : Phase → ℝ) (y : Phase)
    (hpos : 0 < phaseRadialContact y (hamiltonianVectorField F y)) :
    let X := hamiltonianVectorField F y
    let R := (phaseRadialContact y X)⁻¹ • X
    phaseRadialContact y R = 1 ∧
      fderiv ℝ F y R = 0 ∧
      (∀ v : Phase, fderiv ℝ F y v = 0 → phaseSymplecticForm R v = 0) ∧
      phaseRadialContact y X = fderiv ℝ F y y / 2 := by sorry
