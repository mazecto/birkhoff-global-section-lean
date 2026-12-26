import Definitions.Def_BirkhoffGlobalSection_RegularizationModel

namespace BirkhoffGlobalSection

noncomputable section

/-- The elliptic-hyperbolic Hamiltonian of Liu--Salomao, Section 9.2,
with physical energy `h = -c` and angular coordinate translated by `pi`
to center the primary at `q = -mu`. The coordinate order is
`(x1, x2, y1, y2)`, with position before momentum. -/
def ehLeftHamiltonian (μ c : ℝ) (s : Phase) : ℝ :=
  let a := Real.cosh (s 0)
  let b := Real.cos (s 1)
  let D := a ^ 2 - b ^ 2
  ((s 2 + Real.sin (2 * s 1) / 8) ^ 2 +
    (s 3 + Real.sinh (2 * s 0) / 8) ^ 2) / 2 +
    c * D / 4 - a / 2 - Real.sinh (2 * s 0) ^ 2 / 128 -
    Real.sin (2 * s 1) ^ 2 / 128 +
    (1 - 2 * μ) * (-b / 2 - (1 / 2 - μ - a * b) * D / 16)

/-- A point of the left collision circle, choosing the lift compatible with
`z = i / sqrt(2) * sinh((x1 + i*x2)/2)`. -/
def ehLeftCollisionPoint (μ : ℝ) : Phase :=
  ![0, 0, 0, -Real.sqrt (2 * (1 - μ))]

/-- The selected zero-level component in the centered real EH coordinates.
No convexity, regularity, or coordinate transport is built into this definition. -/
def ehLeftEnergyComponent (μ c : ℝ) : Set Phase :=
  connectedComponentIn {s : Phase | ehLeftHamiltonian μ c s = 0}
    (ehLeftCollisionPoint μ)

end

end BirkhoffGlobalSection
