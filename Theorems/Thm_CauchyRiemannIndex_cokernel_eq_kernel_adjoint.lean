import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Lemma 4.17, Proposition 4.18 and Theorem 4.20 (pp. 76–79), on the cylinder: let `D_S`
be asymptotic to nondegenerate loops `S±` of symmetric matrices, `1 < p < ∞` and
`1/p + 1/q = 1`. The cokernel of `D_S : W^{1,p} → L^p` is finite-dimensional, and its dimension
is that of the kernel of the conjugated formal adjoint `D_{S̄} : W^{1,q} → L^q`,
`S̄(s, t) = -C S(s, t)ᵀ C`, where `C` is complex conjugation on `ℂⁿ = ℝ²ⁿ`. -/
theorem cokernel_eq_kernel_adjoint (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤)
    (Splus Sminus : ℝ → Mat n) (hSplus : IsSymLoop Splus) (hSminus : IsSymLoop Sminus)
    (S : ℝ × ℝ → Mat n) (hS : IsAsymptoticTo S Splus Sminus) (hplus : IsNondegenerate Splus) (hminus : IsNondegenerate Sminus)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hpq : 1 / p + 1 / q = 1) :
    FiniteDimensional ℝ (LpCyl n p ⧸ crRange p S) ∧
      Module.finrank ℝ (LpCyl n p ⧸ crRange p S) =
        Module.finrank ℝ (crKernel q (fun x => -(conjMat n * (S x)ᵀ * conjMat n))) := by
  sorry

end CauchyRiemannIndex
