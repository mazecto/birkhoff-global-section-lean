import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- At a point `x ∈ S`, let `J₀` be compatible on `ξ_x`, `K` an involution of `ξ_x` anticommuting with
`J₀` and skew for `ω₀`, and `e ∈ ξ_x` a nonzero vector fixed by `K`. Let
`J = J₀ (√(1 + b₁² + b₂²) - b₁ K - b₂ J₀ K)`. Every linear map `A` preserving `ξ_x` and anticommuting
with `J` on `ξ_x` agrees on `ξ_x` with `J₀ ((b₁c₁ + b₂c₂)/√(1 + b₁² + b₂²) - c₁ K - c₂ J₀ K)` for the
explicit coefficients `c₁, c₂` below, which depend linearly on `A`. -/
theorem eq_of_anticomm_xiDeformation (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) (J₀ K : V 1 →L[ℝ] V 1)
    (hJ₀ : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (J₀ v) ∧ J₀ (J₀ v) = -v ∧ (v ≠ 0 → 0 < omega0 v (J₀ v)) ∧
        omega0 (J₀ v) (J₀ w) = omega0 v w)
    (hK : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K v) ∧ K (K v) = v ∧ K (J₀ v) = -(J₀ (K v)) ∧ omega0 (K v) w = -omega0 v (K w))
    {e : V 1} (he : IsInXi H x e) (he0 : e ≠ 0) (hKe : K e = e) (b₁ b₂ : ℝ) (A : V 1 →L[ℝ] V 1)
    (hA : ∀ v : V 1, IsInXi H x v → IsInXi H x (A v) ∧
      A (J₀ (Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2) • v - (b₁ • K v + b₂ • J₀ (K v)))) =
        -(J₀ (Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2) • A v - (b₁ • K (A v) + b₂ • J₀ (K (A v))))))
    {v : V 1} (hv : IsInXi H x v) :
    let c₁ := omega0 (J₀ (A e) - A (J₀ e)) (J₀ e) / (2 * omega0 e (J₀ e))
    let c₂ := -omega0 (J₀ (A e) - A (J₀ e)) e / (2 * omega0 e (J₀ e))
    J₀ (((b₁ * c₁ + b₂ * c₂) / Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2)) • v -
      (c₁ • K v + c₂ • J₀ (K v))) = A v := by
  sorry

end FiniteEnergyPlane
