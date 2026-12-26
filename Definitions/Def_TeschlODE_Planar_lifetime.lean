import Mathlib

namespace TeschlODE.Planar

/-- Teschl, §6.2, (6.8), p. 189: the maximal interval of existence `I_x = (T₋(x), T₊(x))` of the
autonomous equation `ẋ = f(x)` on the open set `M ⊆ ℝⁿ` (points `Fin n → ℝ`). A time `t` belongs
to `lifetime f M x` iff some integral curve `φ` at `x` (`φ 0 = x`), defined on an open interval
`J ∋ 0, t`, staying in `M` and satisfying `φ'(s) = f(φ(s))` for every `s ∈ J`, is defined at `t`.
This is the union of the domains of all integral curves at `x`, i.e. the domain of the maximal
one (Theorem 2.13 / 6.1). It is empty when `x ∉ M`. -/
def lifetime {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (M : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    Set ℝ :=
  {t | ∃ (J : Set ℝ) (φ : ℝ → Fin n → ℝ), IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ t ∈ J ∧
    φ 0 = x ∧ ∀ s ∈ J, φ s ∈ M ∧ HasDerivAt φ (f (φ s)) s}

end TeschlODE.Planar
