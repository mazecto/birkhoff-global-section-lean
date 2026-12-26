import Definitions.Def_CauchyRiemannIndex_Setting
import Definitions.Def_ConleyZehnder_Setting

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- If `S₁` is asymptotic to `A₊, A₋` and `S₂` is asymptotic to `B₊, B₋`, then the block-diagonal
coefficient `S₁ ⋄ S₂` is asymptotic to `A₊ ⋄ B₊, A₋ ⋄ B₋`. -/
theorem isAsymptoticTo_diamond {m₁ m₂ : ℕ} (S₁ : ℝ × ℝ → Mat m₁) (S₂ : ℝ × ℝ → Mat m₂)
    (Ap Am : ℝ → Mat m₁) (Bp Bm : ℝ → Mat m₂) (h₁ : IsAsymptoticTo S₁ Ap Am)
    (h₂ : IsAsymptoticTo S₂ Bp Bm) :
    IsAsymptoticTo (fun x => ConleyZehnder.diamond (S₁ x) (S₂ x))
      (fun t => ConleyZehnder.diamond (Ap t) (Bp t))
      (fun t => ConleyZehnder.diamond (Am t) (Bm t)) := by
  sorry

end CauchyRiemannIndex
