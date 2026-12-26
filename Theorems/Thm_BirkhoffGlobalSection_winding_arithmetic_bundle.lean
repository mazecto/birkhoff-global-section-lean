import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.Def_BirkhoffGlobalSection_ContactVariationalInterfaces
open BirkhoffGlobalSection Set Filter SignType
open scoped ContDiff Topology
set_option linter.unusedVariables false

theorem BirkhoffGlobalSection.winding_arithmetic_bundle :
(∀ (a b : ℝ) (k : ℤ)
    (hab : a ≤ b) (hwidth : b - a < 1),
    2 * k + 1 ≤ Int.ceil a + Int.ceil b - 1 ↔ (k : ℝ) < a) ∧
(∀ (a b : ℝ)
    (hab : a ≤ b) (hwidth : b - a < 1),
    (3 : ℤ) ≤ Int.ceil a + Int.ceil b - 1 ↔ 1 < a) ∧
(∀ (a b : ℝ) (k : ℤ)
    (ha : (k : ℝ) < a) (hab : a ≤ b) (hb : b < (k : ℝ) + 1),
    Int.ceil a + Int.ceil b - 1 = 2 * k + 1) ∧
(∀ (a b : ℝ) (k : ℤ)
    (ha : a < (k : ℝ)) (hb : (k : ℝ) < b) (hwidth : b - a < 1),
    Int.ceil a + Int.ceil b - 1 = 2 * k) ∧
(∀ (a : ℝ) (k : ℤ)
    (ha : a ≤ (k : ℝ)) (hwidth : (k : ℝ) - a < 1),
    Int.ceil a + Int.ceil (k : ℝ) - 1 = 2 * k - 1) ∧
(∀ (b : ℝ) (k : ℤ)
    (hb : (k : ℝ) < b) (hwidth : b - (k : ℝ) < 1),
    Int.ceil (k : ℝ) + Int.ceil b - 1 = 2 * k) ∧
(∀ (a b : ℝ),
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      Int.ceil (a - ε) + Int.ceil (b - ε) - 1 = Int.ceil a + Int.ceil b - 1) := by sorry
