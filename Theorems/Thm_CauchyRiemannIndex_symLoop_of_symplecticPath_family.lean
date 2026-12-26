import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- A continuous family of `C¹` paths in `Sp(2n)` on `[0, 1]`, starting at `Id` with vanishing
end derivatives and without eigenvalue `1` at time `1`, defines through
`t ↦ J₀ φ'(fract t) J₀ φ(fract t)ᵀ J₀ = -J₀ φ'(fract t) φ(fract t)⁻¹` a continuous family of
nondegenerate loops of symmetric matrices whose fundamental solutions are the given paths on
`[0, 1]`. -/
theorem symLoop_of_symplecticPath_family (n : ℕ) (φ φ' : unitInterval → ℝ → Mat n)
    (hφ : Continuous fun p : unitInterval × ℝ => φ p.1 p.2)
    (hφ' : Continuous fun p : unitInterval × ℝ => φ' p.1 p.2)
    (hd : ∀ s t, HasDerivAt (φ s) (φ' s t) t)
    (hs : ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSymplectic (φ s t))
    (h0 : ∀ s, φ s 0 = 1) (hd0 : ∀ s, φ' s 0 = 0) (hd1 : ∀ s, φ' s 1 = 0)
    (hn : ∀ s, (1 - φ s 1).det ≠ 0) :
    ∃ H : C(unitInterval × ℝ, Mat n),
      (∀ s t, H (s, t) = J₀ n * φ' s (Int.fract t) * J₀ n * (φ s (Int.fract t))ᵀ * J₀ n) ∧
      ∀ s, IsSymLoop (fun t => H (s, t)) ∧ IsNondegenerate (fun t => H (s, t)) ∧
        ∀ Ψ, IsFundamentalSolution (fun t => H (s, t)) Ψ → ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ t = φ s t := by
  sorry

end CauchyRiemannIndex
