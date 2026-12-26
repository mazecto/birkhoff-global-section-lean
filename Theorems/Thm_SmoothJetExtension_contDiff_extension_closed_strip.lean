import Mathlib
open Set Function
open scoped ContDiff

theorem SmoothJetExtension.contDiff_extension_closed_strip
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E × ℝ → F) (hf : ContDiffOn ℝ ∞ f {p : E × ℝ | p.2 ∈ Icc (0 : ℝ) 1})
    (C : Set E) (hC : IsCompact C) (hsupp : ∀ p : E × ℝ, p.1 ∉ C → f p = 0) :
    ∃ H : E × ℝ → F, ContDiff ℝ ∞ H ∧
      EqOn H f {p : E × ℝ | p.2 ∈ Icc (0 : ℝ) 1} := by sorry
