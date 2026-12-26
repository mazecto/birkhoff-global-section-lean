import Definitions.Def_FiniteEnergyPlane_Winding

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `H` be even with `J (-x) = J x`, and let `P` be a prime periodic Reeb orbit with `x(t + T/2) = -x(t)`. If `u` is a fast finite-energy plane asymptotic to `P`, then so is `-u`. -/
theorem isFastPlane_neg_of_even (H : V 1 → ℝ) (he : ∀ x, H (-x) = H x)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJe : ∀ x, J (-x) = J x) (P : ReebOrbit H) (hP : P.IsPrime)
    (hs : ∀ t, P.x (t + P.T / 2) = -P.x t) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) :
    IsFastPlane H J (fun z => -u z) ∧ IsNondegenerateEnd H (fun z => -u z) cylInf P 1 := by
  sorry

end FiniteEnergyPlane
