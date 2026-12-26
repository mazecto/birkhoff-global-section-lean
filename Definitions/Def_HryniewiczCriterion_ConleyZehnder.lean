import Definitions.Def_HryniewiczCriterion_Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The Conley–Zehnder index and dynamical convexity

Hryniewicz, arXiv:1105.2077, §2.1.1 (pp. 5–6): the winding interval `I(φ)` of a path
`φ : [0, 1] → Sp(1)` with `φ(0) = I`, the index `μ̂(I(φ))` of (4), its lower
semicontinuous extension (5) to degenerate paths, and Definition 1.1 (dynamical
convexity). The path attached to a periodic orbit is the linearized flow on `ξ`
written in the global frame `Z₁, Z₂` of `Definitions.Def_HryniewiczCriterion_Basic`.
-/

namespace HryniewiczCriterion

noncomputable section

/-- The unit vector `e^{is} = (cos s, sin s)` of `ℝ²`. -/
def rotationVector (s : ℝ) : Fin 2 → ℝ := ![Real.cos s, Real.sin s]

/-- `θ` is a continuous argument of `t ↦ φ(t) e^{is}` on `[0, 1]` with `θ(0) = s`:
`φ(t) e^{is} = r e^{iθ(t)}` with `r > 0`. -/
def IsAngleLift (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Set.Icc 0 1) ∧ θ 0 = s ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      (φ t).mulVec (rotationVector s) = r • rotationVector (θ t)

/-- The winding interval `I(φ) = {Δ(s) : s ∈ [0, 2π]}`, `Δ(s) = (θ(1, s) - s) / 2π`
(total rotation of `e^{is}` under `φ`, in turns). -/
def windingInterval (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Set ℝ :=
  {d | ∃ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ θ : ℝ → ℝ,
    IsAngleLift φ s θ ∧ d = (θ 1 - s) / (2 * Real.pi)}

/-- The Conley–Zehnder index `μ(φ) = μ̂(I(φ))` of (4)–(5): with `I(φ) = [a, b]`,
`μ̂(J) = lim_{ε → 0⁺} μ̂(J - ε)`, where `μ̂(J) = 2k` if `k ∈ J` and `2k + 1` if
`J ⊂ (k, k + 1)`. In closed form: `2(⌈b⌉ - 1)` if `a ≤ ⌈b⌉ - 1`, else `2⌈b⌉ - 1`. -/
def czIndexOfPath (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℤ :=
  let a := sInf (windingInterval φ)
  let b := sSup (windingInterval φ)
  if a ≤ ((⌈b⌉ - 1 : ℤ) : ℝ) then 2 * (⌈b⌉ - 1) else 2 * ⌈b⌉ - 1

/-- `Y` is the linearized flow of `X_H` along `x`: `Y(0) = id` and
`Y'(t) = DX_H(x(t)) ∘ Y(t)`. -/
def IsLinearizedFlow (H : R4 → ℝ) (x : ℝ → R4) (Y : ℝ → (R4 →L[ℝ] R4)) : Prop :=
  Y 0 = ContinuousLinearMap.id ℝ R4 ∧
    ∀ t : ℝ, HasDerivAt Y ((fderiv ℝ (hamiltonianVectorField H) (x t)).comp (Y t)) t

/-- Projection onto `ker λ₀(x)` along `X_H(x)`. On `T_x S` it turns the linearized
Hamiltonian flow into the linearized Reeb flow on `ξ`. -/
def reebProjection (H : R4 → ℝ) (x v : R4) : R4 :=
  v - (liouvilleForm x v / liouvilleForm x (hamiltonianVectorField H x)) •
    hamiltonianVectorField H x

/-- Coordinates of `v ∈ ξ_x` in the frame `Z₁, Z₂`: `v = a Z₁ + b Z₂` with
`a = ω₀(v, Z₂)`, `b = ω₀(Z₁, v)`. -/
def xiCoords (H : R4 → ℝ) (x v : R4) : Fin 2 → ℝ :=
  ![omega0 v (xiFrame2 H x), omega0 (xiFrame1 H x) v]

/-- The path `φ : [0, 1] → Sp(1)` of a periodic orbit `P = (x, T)`: the linearized
Reeb flow on `ξ` from `x(0)` to `x(Tτ)`, in the frame `Z₁, Z₂`. Column `j` is the
image of `Zⱼ(x(0))`. -/
def linearizedXiPath (H : R4 → ℝ) (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)) :
    ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun τ => Matrix.of fun i j =>
    xiCoords H (P.x (P.T * τ))
      (reebProjection H (P.x (P.T * τ))
        (Y (P.T * τ) (![xiFrame1 H (P.x 0), xiFrame2 H (P.x 0)] j))) i

/-- Hryniewicz Definition 1.1 (after HWZ): every periodic orbit on `S`, prime or
multiply covered, has Conley–Zehnder index at least `3`. (On `S ≅ S³` every orbit
is contractible and `c₁(ξ) = 0`.) -/
def IsDynamicallyConvex (H : R4 → ℝ) : Prop :=
  ∀ (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)),
    IsLinearizedFlow H P.x Y → 3 ≤ czIndexOfPath (linearizedXiPath H P Y)

end

end HryniewiczCriterion
