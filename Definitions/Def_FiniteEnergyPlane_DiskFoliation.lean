import Definitions.Def_FiniteEnergyPlane_SpanningDisk

/-!
# The characteristic foliation of a disk in a star-shaped level

H. Hofer, Invent. Math. 114 (1993), § 5; H. Hofer, K. Wysocki, E. Zehnder, *A characterization of the
tight 3-sphere II*, Comm. Pure Appl. Math. 52 (1999), § 3; U. Hryniewicz, J. Symplectic Geom. 12 (2014),
§ 3.1. Everything is in the setting of `FiniteEnergyPlane_SpanningDisk`: `S = H⁻¹(1) ⊂ V 1 = ℝ⁴` strictly
star-shaped, a disk given by `e : ℂ → V 1`, and its characteristic field `charField e` on the parameter
plane, `(ds ∧ dt)(V, ·) = e*λ₀`.

Conventions.
* A zero of `charField e` is nondegenerate if the linearization there has nonzero determinant, elliptic if
  the determinant is positive and hyperbolic if it is negative. The trace of the linearization is
  `ω₀(∂ₛe, ∂ₜe)`; the zero is positive if the trace is positive and negative if it is negative.
* Integral curves of `charField e` are parametrized by all of `ℝ`.
* The round sphere is `H y = |y|²`, with Reeb field `2 j0 y`; its standard complex structure on `ξ` is `j0`.
-/

namespace FiniteEnergyPlane

noncomputable section

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The trace of the linearization of the characteristic field of `e` at `z`. -/
def charTrace (e : ℂ → V 1) (z : ℂ) : ℝ :=
  LinearMap.trace ℝ ℂ (fderiv ℝ (charField e) z : ℂ →ₗ[ℝ] ℂ)

/-- The determinant of the linearization of the characteristic field of `e` at `z`. -/
def charDet (e : ℂ → V 1) (z : ℂ) : ℝ :=
  LinearMap.det (fderiv ℝ (charField e) z : ℂ →ₗ[ℝ] ℂ)

/-- `z` is a nicely elliptic zero of the characteristic field of `e`: the linearization has two real
eigenvalues (possibly equal) of the same sign. -/
def IsNicelyEllipticZero (e : ℂ → V 1) (z : ℂ) : Prop :=
  charField e z = 0 ∧ 0 < charDet e z ∧ 4 * charDet e z ≤ charTrace e z ^ 2

/-- `σ : ℝ → ℂ` is an integral curve of the characteristic field of `e`. -/
def IsCharCurve (e : ℂ → V 1) (σ : ℝ → ℂ) : Prop :=
  ∀ τ, HasDerivAt σ (charField e (σ τ)) τ

/-- `σ` is a nonconstant `T`-periodic integral curve of the characteristic field of `e`. -/
def IsPeriodicLeaf (e : ℂ → V 1) (σ : ℝ → ℂ) (T : ℝ) : Prop :=
  0 < T ∧ charField e (σ 0) ≠ 0 ∧ IsCharCurve e σ ∧ ∀ τ, σ (τ + T) = σ τ

/-- `e` embeds the disk of radius `ρ > 1` into `S`, and it maps the unit circle onto `C`, positively with
respect to `λ₀`. For a periodic Reeb orbit `P` and `C = x(ℝ)`, `e` is a spanning disk of `x(ℝ)`
parametrized slightly beyond its boundary. -/
def IsSpanningDisk (H : V 1 → ℝ) (C : Set (V 1)) (e : ℂ → V 1) (ρ : ℝ) : Prop :=
  IsEmbeddedDisk H e ρ ∧ e '' sphere 0 1 = C ∧
    ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z))

/-- `e` is a smooth map `ℂ → V 1` that immerses the open disk of radius `ρ > 1` into `S`. -/
def IsImmersedDisk (H : V 1 → ℝ) (e : ℂ → V 1) (ρ : ℝ) : Prop :=
  ContDiff ℝ ∞ e ∧ 1 < ρ ∧ Set.MapsTo e (ball 0 ρ) (energySurface H) ∧
    ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ e z)

/-- `σ` is a closed characteristic leaf of `e` that bounds the domain `Ω ∋ z₀` in the disk of radius `ρ`;
`z₀` is the only zero in `Ω` and is positive and nicely elliptic; and `Ω` contains no closed leaf. -/
def IsClosedLeafDisk (e : ℂ → V 1) (ρ : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ) : Prop :=
  IsPeriodicLeaf e σ T ∧ IsOpen Ω ∧ IsConnected Ω ∧ closure Ω ⊆ ball 0 ρ ∧
    frontier Ω = Set.range σ ∧ z₀ ∈ Ω ∧ (∀ z ∈ Ω, charField e z = 0 ↔ z = z₀) ∧
    IsNicelyEllipticZero e z₀ ∧ 0 < charTrace e z₀ ∧
    ∀ (σ' : ℝ → ℂ) (T' : ℝ), IsPeriodicLeaf e σ' T' → ¬ Set.range σ' ⊆ Ω

/-- Through every point of `W` there is an integral curve of the characteristic field of `e` on `(-∞, 0]`
that stays in `W` and tends to `z₀` at `-∞`. -/
def LeavesIssueFrom (e : ℂ → V 1) (z₀ : ℂ) (W : Set ℂ) : Prop :=
  ∀ z ∈ W, ∃ σ : ℝ → ℂ, σ 0 = z ∧ Tendsto σ atBot (𝓝 z₀) ∧
    ∀ τ ≤ 0, σ τ ∈ W ∧ HasDerivWithinAt σ (charField e (σ τ)) (Set.Iic 0) τ

/-- The round sphere is the level `1` of `y ↦ |y|²`. -/
def roundH (y : V 1) : ℝ := dot y y

/-- The constant field `j0` of complex structures on `V 1`. -/
def roundJ (_ : V 1) : V 1 →L[ℝ] V 1 :=
  ContinuousLinearMap.pi fun k : Fin (2 * (1 + 1)) =>
    if h : (k : ℕ) % 2 = 0 then
      -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (1 + 1)) => ℝ)
        ⟨k + 1, by have := k.2; omega⟩)
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (1 + 1)) => ℝ)
        ⟨k - 1, by have := k.2; omega⟩

end

end FiniteEnergyPlane
