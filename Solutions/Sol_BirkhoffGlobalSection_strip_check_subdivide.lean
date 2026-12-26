import Definitions.Def_BirkhoffGlobalSection_StripCertificate



namespace BirkhoffGlobalSection.StripSub

open StripCheck

theorem strip_check_subdivide_aux (m1 C1 m2 C2 : Int) (l r : T) (rc hr wc hw : Int) :
    (∀ h a b : Int, hr = 2 * h → a = rc - h → b = rc + h → chk m1 C1 m2 C2 l a h wc hw = true →
      chk m1 C1 m2 C2 r b h wc hw = true → chk m1 C1 m2 C2 (.R l r) rc hr wc hw = true) ∧
    (∀ h a b : Int, hw = 2 * h → a = wc - h → b = wc + h → chk m1 C1 m2 C2 l rc hr a h = true →
      chk m1 C1 m2 C2 r rc hr b h = true → chk m1 C1 m2 C2 (.W l r) rc hr wc hw = true) := by 
  have e : ∀ h : Int, 2 * h / 2 = h := fun h => by omega
  have e' : ∀ h : Int, 2 * h % 2 = 0 := fun h => by omega
  constructor
  · rintro h a b rfl rfl rfl h1 h2
    simp only [chk, e, e', h1, h2, decide_true, Bool.and_self]
  · rintro h a b rfl rfl rfl h1 h2
    simp only [chk, e, e', h1, h2, decide_true, Bool.and_self]

end BirkhoffGlobalSection.StripSub

open BirkhoffGlobalSection

open StripCheck in
theorem solution (m1 C1 m2 C2 : Int) (l r : T) (rc hr wc hw : Int) :
    (∀ h a b : Int, hr = 2 * h → a = rc - h → b = rc + h → chk m1 C1 m2 C2 l a h wc hw = true →
      chk m1 C1 m2 C2 r b h wc hw = true → chk m1 C1 m2 C2 (.R l r) rc hr wc hw = true) ∧
    (∀ h a b : Int, hw = 2 * h → a = wc - h → b = wc + h → chk m1 C1 m2 C2 l rc hr a h = true →
      chk m1 C1 m2 C2 r rc hr b h = true → chk m1 C1 m2 C2 (.W l r) rc hr wc hw = true) :=
  BirkhoffGlobalSection.StripSub.strip_check_subdivide_aux m1 C1 m2 C2 l r rc hr wc hw
