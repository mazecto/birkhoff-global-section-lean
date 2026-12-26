import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Compatible complex structures on `ξ` from upper-half-plane-valued functions. Let
`τ : V 1 → ℂ` be smooth with `Im τ > 0` everywhere, and write `τ = σ + iρ`. Then there is a
smooth compatible complex structure `J` on `ξ` which, in Hryniewicz's global frame `Z₁, Z₂`, is
the matrix `[[σ, -(1 + σ²)/ρ], [ρ, -σ]]`. That is, for `x ∈ S` and `v ∈ ξ_x` with frame coordinates
`p + iq = xiCoordC H x v`, the frame coordinates of `J(x) v` are
`(σ p - (1 + σ²) q / ρ) + i (ρ p - σ q)`, evaluated at `τ(x)`. -/
theorem exists_isCompatibleXiStructure_xiCoordC_eq (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (τ : V 1 → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (him : ∀ y, 0 < (τ y).im) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧
      ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        xiCoordC H x (J x v) =
          ⟨(τ x).re * (xiCoordC H x v).re -
              (1 + (τ x).re ^ 2) / (τ x).im * (xiCoordC H x v).im,
            (τ x).im * (xiCoordC H x v).re - (τ x).re * (xiCoordC H x v).im⟩ := by
  sorry

end FiniteEnergyPlane
