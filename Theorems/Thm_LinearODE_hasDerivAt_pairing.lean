import Mathlib

open Filter Topology Set

namespace LinearODE

/-- Let `x_ε` solve `x' = (A(t) + ε B(t)) x` on `[0, T]` with `x_ε(0) = v` independent of `ε`, let `w` solve
the equation for `ε = ε₀`, and let `Ω` be a bounded bilinear form for which `A(t) + ε₀ B(t)` is skew. Then
`ε ↦ Ω(w(T), x_ε(T))` has derivative `∫₀ᵀ Ω(w(t), B(t) x_{ε₀}(t)) dt` at `ε₀`. -/
theorem hasDerivAt_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) {A B : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) {ε₀ : ℝ}
    (hskew : ∀ t ∈ Icc 0 T, ∀ u v : E,
      Ω ((A t + ε₀ • B t) u) v + Ω u ((A t + ε₀ • B t) v) = 0)
    {w : ℝ → E} (hw : ∀ t ∈ Icc 0 T, HasDerivAt w ((A t + ε₀ • B t) (w t)) t)
    {x : ℝ → ℝ → E} {v : E} (hx0 : ∀ ε, x ε 0 = v)
    (hx : ∀ ε, ∀ t ∈ Icc 0 T, HasDerivAt (x ε) ((A t + ε • B t) (x ε t)) t) :
    HasDerivAt (fun ε => Ω (w T) (x ε T)) (∫ t in (0 : ℝ)..T, Ω (w t) (B t (x ε₀ t))) ε₀ := by sorry

end LinearODE
