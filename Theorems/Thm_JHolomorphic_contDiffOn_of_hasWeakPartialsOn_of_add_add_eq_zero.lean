import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Set
open scoped ContDiff ENNReal

/-- Let `F` be a finite-dimensional real normed space with a linear complex structure `J₀F`,
`m : ℂ → F → F` jointly `C^∞`, `q > 2` and `U ⊆ ℂ` open. Let `u` be continuous on `U` with weak
partial derivatives `us`, `ut` on `U` lying in `L^q` on every compact subset of `U`. If
`us + J₀F ut + m(z, u) = 0` almost everywhere on `U`, then `u` is `C^∞` on `U`. -/
theorem contDiffOn_of_hasWeakPartialsOn_of_add_add_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (J₀F : F →L[ℝ] F) (hJ : ∀ y, J₀F (J₀F y) = -y)
    (m : ℂ → F → F) (hm : ContDiff ℝ ∞ (fun x : ℂ × F => m x.1 x.2))
    (q : ℝ) (hq : 2 < q) (U : Set ℂ) (hU : IsOpen U) (u us ut : ℂ → F)
    (hu : ContinuousOn u U) (hw : HasWeakPartialsOn U u us ut)
    (hLp : ∀ K ⊆ U, IsCompact K →
      MemLp us (ENNReal.ofReal q) (volume.restrict K) ∧ MemLp ut (ENNReal.ofReal q) (volume.restrict K))
    (heq : ∀ᵐ z ∂(volume.restrict U), us z + J₀F (ut z) + m z (u z) = 0) :
    ContDiffOn ℝ ∞ u U := by
  sorry

end JHolomorphic
