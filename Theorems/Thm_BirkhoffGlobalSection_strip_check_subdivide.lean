import Definitions.Def_BirkhoffGlobalSection_StripCertificate

namespace BirkhoffGlobalSection

open StripCheck in
/-- The subdivision test succeeds on a cell if it succeeds on its two halves. -/
theorem strip_check_subdivide (m1 C1 m2 C2 : Int) (l r : T) (rc hr wc hw : Int) :
    (∀ h a b : Int, hr = 2 * h → a = rc - h → b = rc + h → chk m1 C1 m2 C2 l a h wc hw = true →
      chk m1 C1 m2 C2 r b h wc hw = true → chk m1 C1 m2 C2 (.R l r) rc hr wc hw = true) ∧
    (∀ h a b : Int, hw = 2 * h → a = wc - h → b = wc + h → chk m1 C1 m2 C2 l rc hr a h = true →
      chk m1 C1 m2 C2 r rc hr b h = true → chk m1 C1 m2 C2 (.W l r) rc hr wc hw = true) := by sorry

end BirkhoffGlobalSection
