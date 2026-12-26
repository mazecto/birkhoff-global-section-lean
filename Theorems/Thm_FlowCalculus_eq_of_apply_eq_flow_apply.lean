import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

/-- Short flow times cannot move a compact transverse piece of an embedded surface onto the
surface elsewhere. Let `Φ` be a `C¹` family of maps with `Φ 0 = id`, let `e : ℂ → E` be `C¹` and
injective on a compact set `L`, and let `K ⊆ L` be compact with the map `(t, z) ↦ Φ t (e z)` having
injective derivative at `(0, z)` for every `z ∈ K`. Then there is `δ > 0` such that
`e z₁ = Φ t (e z₂)` with `z₁ ∈ L`, `z₂ ∈ K` and `|t| < δ` forces `z₁ = z₂`. -/
theorem FlowCalculus.eq_of_apply_eq_flow_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (Φ : ℝ → E → E) (hΦ : ContDiff ℝ 1 (fun p : ℝ × E => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (e : ℂ → E) (he : ContDiff ℝ 1 e) (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ L) (hinj : Set.InjOn e L)
    (hD : ∀ z ∈ K, Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 (e p.2)) (0, z))) :
    ∃ δ > 0, ∀ z₁ ∈ L, ∀ z₂ ∈ K, ∀ t : ℝ, |t| < δ → e z₁ = Φ t (e z₂) → z₁ = z₂ := by
  sorry
