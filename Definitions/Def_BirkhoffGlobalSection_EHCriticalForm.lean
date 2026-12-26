import Mathlib

/-!
# The critical elliptic-hyperbolic level: position function and a condition on positions

In coordinates `(x₁, x₂)` with `a = cosh x₁`, `b = cos x₂`, twice the kinetic term of the elliptic-hyperbolic Hamiltonian on its
zero level is `nF m k a b`, where `m = 2μ - 1` and `k = c + (1 - m²)/8`. At the first critical energy, `m` and `k` are the
functions `h ww(h)/q0(h)` and `kq(h)/q0(h)` of `h ∈ [0, 1)`, twice the distance from the midpoint of the primaries to the inner
Lagrange point.
-/

namespace BirkhoffGlobalSection.EHForm

noncomputable section

/-- The position function. -/
def nF (m k a b : ℝ) : ℝ :=
  a - m * b - k / 2 * (a ^ 2 - b ^ 2) + (a ^ 4 - b ^ 4) / 16 + m / 8 * (a ^ 3 * b - a * b ^ 3)
/-- Its derivative in `a`. -/
def nFa (m k a b : ℝ) : ℝ := 1 - k * a + a ^ 3 / 4 + m / 8 * (3 * a ^ 2 * b - b ^ 3)
/-- Its derivative in `b`. -/
def nFb (m k a b : ℝ) : ℝ := -m + k * b - b ^ 3 / 4 + m / 8 * (a ^ 3 - 3 * a * b ^ 2)
/-- Its second derivative in `a`. -/
def nFaa (m k a b : ℝ) : ℝ := -k + 3 * a ^ 2 / 4 + 3 * m / 4 * a * b
/-- Its second derivative in `b`. -/
def nFbb (m k a b : ℝ) : ℝ := k - 3 * b ^ 2 / 4 - 3 * m / 4 * a * b
/-- Its mixed second derivative. -/
def nFab (m a b : ℝ) : ℝ := 3 * m / 8 * (a ^ 2 - b ^ 2)

/-- Second derivative of `(x₁, x₂) ↦ nF m k (cosh x₁) (cos x₂)` in the direction `(x, y)`, with `sh = sinh x₁`,
`sn = sin x₂`. -/
def N2 (m k a b sh sn x y : ℝ) : ℝ :=
  (nFaa m k a b * sh ^ 2 + nFa m k a b * a) * x ^ 2 - 2 * nFab m a b * sh * sn * x * y
    + (nFbb m k a b * sn ^ 2 - nFb m k a b * b) * y ^ 2

/-- Denominator of the parametrisation of the critical level. -/
def q0 (h : ℝ) : ℝ := 7 + 10 * h ^ 2 - h ^ 4
/-- Numerator of `m / h`. -/
def ww (h : ℝ) : ℝ := h ^ 4 - 2 * h ^ 2 + 17
/-- Numerator of `k`. -/
def kq (h : ℝ) : ℝ := (h ^ 6 + 21 * h ^ 4 + 51 * h ^ 2 + 119) / 8

/-- Positions between the light primary and the inner Lagrange point, bounded by an explicit curve. -/
def Pos (h a b : ℝ) : Prop :=
  1 ≤ a ∧ h ≤ b ∧ b ≤ 1 ∧ 4 * (1 - h) ^ 3 * (a - 1) ≤ (b - h) ^ 2 * (5 * (1 - h) ^ 2 - (b - h) ^ 2)

/-- Two inequalities for quadratic forms at a position with `nF m k a b > 0`: strict concavity of the square root of the
position function with a margin, and nonnegativity of a second form. -/
def CritForm (m k a b : ℝ) : Prop :=
  ∀ sh sn x y : ℝ, sh ^ 2 = a ^ 2 - 1 → sn ^ 2 = 1 - b ^ 2 → (x ≠ 0 ∨ y ≠ 0) →
    0 < -N2 m k a b sh sn x y / 2 + (nFa m k a b * sh * x - nFb m k a b * sn * y) ^ 2 / (4 * nF m k a b)
        - Real.sqrt (nF m k a b) * (|a * sh| * x ^ 2 + |b * sn| * y ^ 2) ∧
    0 ≤ (2 * a ^ 2 - 1) * x ^ 2 + (2 * b ^ 2 - 1) * y ^ 2
        + ((nFa m k a b * sh * x - nFb m k a b * sn * y) / (2 * nF m k a b)) ^ 2 * (a ^ 2 - b ^ 2)
        - (nFa m k a b * sh * x - nFb m k a b * sn * y) / nF m k a b * (a * sh * x + b * sn * y)

end

end BirkhoffGlobalSection.EHForm
