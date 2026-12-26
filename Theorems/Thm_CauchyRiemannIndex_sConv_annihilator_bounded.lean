import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Let `S∞` be a nondegenerate loop of symmetric matrices, `D = ∂ₛ + J₀ ∂ₜ + S∞(t)`, and
`g ∈ L^q` of the cylinder (`1 ≤ q ≤ ∞`) with `∫ ⟨D u, g⟩ = 0` for every test section `u`. For a
smooth compactly supported `ρ : ℝ → ℝ`, the convolution of `g` with `ρ` in the `s`-variable,
`G(s, t) = ∫ ρ(σ) g(s - σ, t) dσ`, is essentially bounded on the cylinder. -/
theorem sConv_annihilator_bounded (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (Sinf : ℝ → Mat n)
    (hS : IsSymLoop Sinf) (hnd : IsNondegenerate Sinf) (g : LpCyl n q)
    (hg : ∀ u : ℝ × ℝ → Vec n, IsTestSection u →
      ∫ x, inner ℝ (crOp (fun x : ℝ × ℝ => Sinf x.2) u x) (g x) ∂cylMeasure = 0)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) :
    ∃ C : ℝ, ∀ᵐ x ∂cylMeasure, ‖∫ σ, ρ σ • g (x.1 - σ, x.2)‖ ≤ C := by
  sorry

end CauchyRiemannIndex
