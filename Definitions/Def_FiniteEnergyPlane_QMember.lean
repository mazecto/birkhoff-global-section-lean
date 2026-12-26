import Definitions.Def_FiniteEnergyPlane_TubeFamily

/-!
# The plane maps of the weighted cylinder unknowns

For unknowns `x = (ζT, c, ζN) ∈ QDom` (see `FiniteEnergyPlane_TubeFamily`), the map
`qMember χT χN β x : ℂ → ℂ × ℂ` is the map `G = (ψ, v)` that `x` parametrizes, read on the plane:
at `z = e^{2π(s+it)} ≠ 0`,
* `ψ(z) = z + e^{χT(s)} ζT(s, t)`;
* `v(z) = β(s) c + e^{χN(s)} ζN(s, t)`;

and `G(0) = (0, c)`. Here `ζT, ζN` are evaluated through `qRep`, a continuous `1`-periodic
representative of their first component (`0` if there is none), and `(s, t) = cylCoord z`.
For a curve `γ : ℝ → QDom`, `qFamily χT χN β γ (z, t) = qMember χT χN β (γ t) z`.
-/

namespace FiniteEnergyPlane

open MeasureTheory CauchyRiemannIndex
open scoped Real

noncomputable section

open Classical in
/-- A continuous `1`-periodic representative of the first component of `w ∈ W^{1,4}`, if one
exists, and `0` otherwise. -/
def qRep (w : ↥(W1p 4 1)) : ℝ × ℝ → Vec 1 :=
  if h : ∃ g : ℝ × ℝ → Vec 1, Continuous g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      (((w : Triple 1 4).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] g) then Classical.choose h else 0

/-- Cylinder coordinates `(log |z| / 2π, arg z / 2π)` of `z ≠ 0`, so `z = e^{2π(s+it)}`. -/
def cylCoord (z : ℂ) : ℝ × ℝ := (Real.log ‖z‖ / (2 * π), Complex.arg z / (2 * π))

open Classical in
/-- The plane map `ℂ → ℂ × ℂ` parametrized by `x = (ζT, c, ζN)`. -/
def qMember (χT χN β : ℝ → ℝ) (x : QDom) (z : ℂ) : ℂ × ℂ :=
  if z = 0 then (0, x.2.1) else
    (z + (Real.exp (χT (cylCoord z).1) : ℂ) * vecToC (qRep x.1 (cylCoord z)),
      (β (cylCoord z).1 : ℂ) * x.2.1 +
        (Real.exp (χN (cylCoord z).1) : ℂ) * vecToC (qRep x.2.2 (cylCoord z)))

/-- The family of plane maps along a curve `γ : ℝ → QDom`. -/
def qFamily (χT χN β : ℝ → ℝ) (γ : ℝ → QDom) (p : ℂ × ℝ) : ℂ × ℂ :=
  qMember χT χN β (γ p.2) p.1

end

end FiniteEnergyPlane
