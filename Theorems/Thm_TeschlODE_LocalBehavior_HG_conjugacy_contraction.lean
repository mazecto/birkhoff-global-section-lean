import Mathlib

namespace TeschlODE.LocalBehavior.HG

theorem conjugacy_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
(T Tinv P : E →L[ℝ] E)
    (hTTi : ∀ v, T (Tinv v) = v) (hTiT : ∀ v, Tinv (T v) = v)
    (hPP : ∀ v, P (P v) = P v) (hPT : ∀ v, P (T v) = T (P v))
    (θ p ε M1 M2 : ℝ) (hθ : 0 ≤ θ) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hTP : ∀ v, ‖T (P v)‖ ≤ θ * ‖v‖) (hTQ : ∀ v, ‖Tinv (v - P v)‖ ≤ θ * ‖v‖)
    (hPn : ∀ v, ‖P v‖ ≤ p * ‖v‖)
    (g1 g2 F2inv : E → E)
    (hg1 : ∀ x y, ‖g1 x - g1 y‖ ≤ ε * ‖x - y‖) (hg1b : ∀ x, ‖g1 x‖ ≤ M1)
    (hg2 : Continuous g2) (hg2b : ∀ x, ‖g2 x‖ ≤ M2)
    (hF2i : Continuous F2inv) (hF2a : ∀ x, F2inv (T x + g2 x) = x)
    (hF2b : ∀ y, T (F2inv y) + g2 (F2inv y) = y)
    (hsmall : 2 * θ + ε * (p + θ) < 1) :
    ∃ h : BoundedContinuousFunction E E, (∀ x, (T x + g2 x) + h (T x + g2 x) = T (x + h x) + g1 (x + h x)) ∧
      (∀ x, ‖h x‖ ≤ (p + θ) * (M1 + M2) / (1 - (2 * θ + ε * (p + θ)))) ∧
      ∀ h' : BoundedContinuousFunction E E, (∀ x, (T x + g2 x) + h' (T x + g2 x) = T (x + h' x) + g1 (x + h' x)) →
        h' = h := by sorry

end TeschlODE.LocalBehavior.HG
