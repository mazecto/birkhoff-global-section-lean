import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer–Wysocki–Zehnder: Hryniewicz 2014, Theorem 2.18. Let `Γ ⊆ ℂ` be finite and `u` a
nonconstant finite-energy `J̃`-holomorphic curve on `ℂ \ Γ` all of whose punctures in `Γ` are
negative (`a → -∞`). If its `dλ`-energy vanishes, there are a nonconstant polynomial `p` with zero
set `Γ` and a periodic Reeb orbit `P` such that `u = F_P ∘ p` on `ℂ \ Γ`, where `F_P` is the trivial
cylinder over `P`. (Hryniewicz's `F_P(e^{2π(s+it)}) = (Ts, x(Tt))` reads `F_P(w) = |w|^{T/π} x(T arg w / 2π)`
in the coordinate `y = e^{2a} x`. "Nonconstant" is explicit here; it is implicit in his
"finite-energy surface".) -/
theorem eq_trivialCylinder_comp_polynomial {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (Γ : Finset ℂ) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (↑Γ)ᶜ u)
    (hnc : ∃ z₁ ∉ Γ, ∃ z₂ ∉ Γ, u z₁ ≠ u z₂)
    (hneg : ∀ z₀ ∈ Γ, Tendsto (fun z => aCoord H (u z)) (𝓝[≠] z₀) atBot)
    (hzero : dlambdaEnergy H (↑Γ)ᶜ u = 0) :
    ∃ p : Polynomial ℂ, 0 < p.natDegree ∧ {z | p.eval z = 0} = ↑Γ ∧
      ∃ P : ReebOrbit H, ∀ z ∉ Γ, u z = trivialCylinder P (p.eval z) := by
  sorry

end FiniteEnergyPlane
