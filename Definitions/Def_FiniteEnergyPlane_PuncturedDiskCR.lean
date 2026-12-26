import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Real Cauchy–Riemann operators on a punctured disk

H. Hofer, K. Wysocki, E. Zehnder, *Properties of pseudoholomorphic curves in symplectizations III*
(1999), § 11; C. Wendl, *Lectures on Symplectic Field Theory*, Lectures 3–5. Spaces and weights are
those of `FiniteEnergyPlane_GraphChart`: `cylW2p Γ₀`, `cylW1p Γ₀`, `w = cylWeight Γ₀`.

Conventions.
* Coefficients are maps `E, B : ℂ → (ℂ →L[ℝ] ℂ)` on a neighbourhood of the closed unit disk minus `Γ₀`,
  with `E z ∘ E z = -1`. The operator is `v ↦ w • (E ∂ₓv - ∂_y v + B v)`.
* `σ = 1` if `(1, E z 1)` is a positive basis of `ℂ` for every `z`, and `σ = -1` if it is negative.
* Near `w₀ ∈ Γ₀` use `(s, t) ↦ cylEndAt w₀ s t = w₀ + e^{-2π(s + it)}`. There
  `E ∂ₛv - ∂ₜv + B̃ v = -2π (x - y E) (E ∂ₓv - ∂_y v + B v)` with `x + iy = cylEndAt w₀ s t - w₀` and
  `B̃ = cylCRCoeff E B w₀`.
* For a frame `N(t) : ℝ² → ℂ`, the substitution `v = N ζ` turns `E ∂ₛv - ∂ₜv + B̃ v` into
  `E N (∂ₛζ + J₀ ∂ₜζ + S ζ)` when `E N = N J₀` and `B̃ N = N' + N J₀ S`.
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

noncomputable section

/-- A real `2 × 2` matrix as a continuous linear map of `ℝ² = CauchyRiemannIndex.Vec 1`. -/
def matVecCLM (M : CauchyRiemannIndex.Mat 1) :
    CauchyRiemannIndex.Vec 1 →L[ℝ] CauchyRiemannIndex.Vec 1 :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

/-- `E, B` are smooth coefficients of a real Cauchy–Riemann operator of fibre orientation `σ = ±1` on
a neighbourhood of the closed unit disk minus `Γ₀`: `E z ∘ E z = -1` and `σ · Im (E z 1) > 0`. -/
def IsCRCoeff (Γ₀ : Finset ℂ) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ ∃ R : ℝ, 1 < R ∧
    ContDiffOn ℝ ∞ E (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ∧
    ContDiffOn ℝ ∞ B (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ∧
    ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ),
      (E z).comp (E z) = -ContinuousLinearMap.id ℝ ℂ ∧ 0 < (σ : ℝ) * (E z 1).im

/-- The continuous linear map `T : cylW2p Γ₀ → cylW1p Γ₀` is the operator
`v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`: for the jet `x = (v, w Dv, w² D²v)`, the `L⁴`
component of `T x` is `E (w Dv 1) - w Dv i + w • B v` almost everywhere. -/
def IsCROperator (Γ₀ : Finset ℂ) (E B : ℂ → ℂ →L[ℝ] ℂ) (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) : Prop :=
  ∀ x : cylW2p Γ₀, ⇑(T x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
    E z ((x : CylJet2 Γ₀).2.1 z ![1]) - (x : CylJet2 Γ₀).2.1 z ![Complex.I] +
      cylWeight Γ₀ z • B z ((x : CylJet2 Γ₀).1 z)

/-- The zeroth-order coefficient `B̃ (s, t) = -2π (x - y E) B` at `z = cylEndAt w₀ s t`,
`x + iy = z - w₀`, of the operator in the cylindrical coordinates `(s, t)` at `w₀`. -/
def cylCRCoeff (E B : ℂ → ℂ →L[ℝ] ℂ) (w₀ : ℂ) (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ :=
  let z := cylEndAt w₀ p.1 p.2
  (-(2 * π)) • ((z - w₀).re • B z - (z - w₀).im • (E z).comp (B z))

/-- At the puncture `w₀` the operator with coefficients `E, B` is asymptotic, in the frame `N`, to
`∂ₛ + J₀ ∂ₜ + S(t)`: `S` is a smooth loop of symmetric matrices, `N` a smooth `1`-periodic family of
injective maps `ℝ² → ℂ`, and `E N - N J₀ → 0`, `B̃ N - (N' + N J₀ S) → 0` in `C^∞` as `s → ∞`. -/
def IsCRAsymptotic (E B : ℂ → ℂ →L[ℝ] ℂ) (w₀ : ℂ) (S : ℝ → CauchyRiemannIndex.Mat 1)
    (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) : Prop :=
  CauchyRiemannIndex.IsSymLoop S ∧ (∀ i j, ContDiff ℝ ∞ (fun t => S t i j)) ∧
    ContDiff ℝ ∞ N ∧ Function.Periodic N 1 ∧ (∀ t, Function.Injective (N t)) ∧
    TendstoZeroCInfty (fun p : ℝ × ℝ => (E (cylEndAt w₀ p.1 p.2)).comp (N p.2) -
      (N p.2).comp (matVecCLM (CauchyRiemannIndex.J₀ 1))) ∧
    TendstoZeroCInfty (fun p : ℝ × ℝ => (cylCRCoeff E B w₀ p).comp (N p.2) -
      (deriv N p.2 + (N p.2).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S p.2)))))

end

end FiniteEnergyPlane
