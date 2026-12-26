import Definitions.Def_BirkhoffGlobalSection

/-!
# A finite test on a strip of positions

Fixed-point affine arithmetic in two noise symbols, scale `2^24`, and a Boolean test on a subdivision of
the rectangle `0 ≤ r ≤ R`, `-1 ≤ w ≤ 1`, where `r` is the distance to the primary at `(-μ, 0)` and `w` the
cosine of the angle to the axis of the primaries.
-/

namespace BirkhoffGlobalSection.StripCheck

/-- The scale `2^24`. -/
def S : Int := 16777216

/-- `c + a d₁ + b d₂ ± e`, all scaled by `S`. -/
structure A3 where
  c : Int
  a : Int
  b : Int
  e : Int

namespace A3

/-- Absolute value. -/
def ab (z : Int) : Int := (z.natAbs : Int)
/-- Total radius. -/
def rad (A : A3) : Int := ab A.a + ab A.b + A.e
/-- Constant. -/
def cst (n : Int) : A3 := ⟨n, 0, 0, 0⟩
/-- Sum. -/
def add (A B : A3) : A3 := ⟨A.c + B.c, A.a + B.a, A.b + B.b, A.e + B.e⟩
/-- Difference. -/
def sub (A B : A3) : A3 := ⟨A.c - B.c, A.a - B.a, A.b - B.b, A.e + B.e⟩
/-- Integer multiple. -/
def isc (n : Int) (A : A3) : A3 := ⟨n * A.c, n * A.a, n * A.b, ab n * A.e⟩
/-- Product, with rounding error. -/
def mul (A B : A3) : A3 :=
  ⟨A.c * B.c / S, (A.c * B.a + B.c * A.a) / S, (A.c * B.b + B.c * A.b) / S,
    (ab A.c * B.e + ab B.c * A.e + rad A * rad B) / S + 4⟩
/-- Lower bound. -/
def lo (A : A3) : Int := A.c - rad A
/-- Upper bound. -/
def hi (A : A3) : Int := A.c + rad A

end A3

open A3

/-- Affine approximation of `1 / √M`. -/
def uLin (M : A3) (u0 : Int) : A3 :=
  let t := u0 * u0 / S * u0 / S
  ⟨u0, -(t * M.a) / (2 * S), -(t * M.b) / (2 * S), 0⟩

/-- Validity of the error bound `e` for the inverse square root. -/
def uOK (M : A3) (u0 e : Int) : Bool :=
  let U := uLin M u0
  let ρ := sub (cst S) (mul (mul U U) M)
  let R := ab ρ.c + rad ρ
  let Ul := lo U
  let Ml := lo M
  decide (0 ≤ e) && decide (e ≤ Ul) && decide (0 < Ul) && decide (0 < Ml)
    && decide (R * S * S ≤ e * (2 * Ul - e) * Ml)

/-- Enclosure of the inverse square root. -/
def uEnc (M : A3) (u0 e : Int) : A3 := { uLin M u0 with e := e }


/-- Position-dependent quantities, common to all mass ratios. -/
structure Geo where
  r : A3
  s2 : A3
  a0 : A3
  rv : A3
  r2 : A3
  p1 : A3
  q : A3
  a1 : A3
  d1 : A3
  b1 : A3

/-- Enclosure of the squared distance to the second primary. -/
def geoM (r w : A3) : A3 := sub (add (cst S) (mul r r)) (isc 2 (mul r w))

/-- Enclosures of the position-dependent quantities. -/
def geo (r w u : A3) : Geo :=
  let r2 := mul r r
  let X := mul r w
  let G := sub r2 X
  let u2 := mul u u
  let u3 := mul u2 u
  let u5 := mul u3 u2
  let q := sub (cst S) u3
  let s2 := sub (cst S) (mul w w)
  let v := add (sub (add (cst S) r2) (isc 2 X)) (isc 2 u)
  { r := r, s2 := s2, a0 := add (cst (2 * S)) (mul r2 r), rv := mul r v, r2 := r2
    p1 := add v (isc 2 (mul G q)), q := q
    a1 := add (add v (mul q (sub (isc 14 r2) (isc 10 X)))) (isc 12 (mul (mul G G) u5))
    d1 := add (add v (mul q (add (isc 2 r2) (isc 2 X)))) (isc 12 (mul (mul r2 s2) u5))
    b1 := add (isc 3 q) (isc 6 (mul G u5)) }

/-- Enclosure of twice the squared kinetic term. -/
def twoN (m C : Int) (g : Geo) : A3 :=
  sub (add (mul (cst (S - m)) g.a0) (mul (cst m) g.rv)) (mul (cst C) g.r)

/-- Bound for the absolute value. -/
def bb (A : A3) : Int := ab A.c + rad A

/-- Positivity test for the reduced quadratic form with multipliers `σ, τ, k, k', ma, mb`. -/
def pdOK (m C : Int) (g : Geo) (σ τ k k' ma mb : Int) : Bool :=
  let N := twoN m C g
  let P := sub (add (mul (cst (S - m)) (isc 3 g.r2)) (mul (cst m) g.p1)) (cst C)
  let rF := mul g.r (mul (cst m) g.q)
  let A := sub (sub (cst C) (mul (cst (S - m)) (isc 15 g.r2))) (mul (cst m) g.a1)
  let D := sub (sub (cst C) (mul (cst (S - m)) (isc 3 g.r2))) (mul (cst m) g.d1)
  let B := isc (-2) (mul (cst m) g.b1)
  let mag := add (mul (cst k) g.r) (mul (cst k') N)
  let σN := mul (cst σ) N
  let EA := sub (add A (mul g.r (mul (cst σ) (sub (isc 2 P) σN)))) (mul (cst ma) mag)
  let ED := sub (add D (mul g.r (mul g.s2 (mul (cst τ) (sub (isc 4 rF) (mul (cst τ) N))))))
    (mul (cst mb) mag)
  let EB := mul g.r (add (add B (isc 2 (mul (cst σ) rF))) (mul (cst τ) (sub P σN)))
  decide (0 < lo EA) && decide (0 < lo ED) && decide (bb EB * bb EB * hi g.s2 < lo EA * lo ED * S)

/-- Subdivision tree: halve in `r`, halve in `w`, excluded cell, positive cell. -/
inductive T where
  | R (l r : T)
  | W (l r : T)
  | N (u e : Int)
  | P (u e σ τ k k' ma mb : Int)

/-- Test of a subdivision tree at two mass ratios and energies. -/
def chk (m1 C1 m2 C2 : Int) : T → Int → Int → Int → Int → Bool
  | .R l r, rc, hr, wc, hw => decide (hr % 2 = 0) && (chk m1 C1 m2 C2 l (rc - hr / 2) (hr / 2) wc hw
      && chk m1 C1 m2 C2 r (rc + hr / 2) (hr / 2) wc hw)
  | .W l r, rc, hr, wc, hw => decide (hw % 2 = 0) && (chk m1 C1 m2 C2 l rc hr (wc - hw / 2) (hw / 2)
      && chk m1 C1 m2 C2 r rc hr (wc + hw / 2) (hw / 2))
  | .N u e, rc, hr, wc, hw =>
      let r : A3 := ⟨rc, hr, 0, 0⟩
      let w : A3 := ⟨wc, 0, hw, 0⟩
      let M := geoM r w
      let g := geo r w (uEnc M u e)
      uOK M u e && decide (hi (twoN m1 C1 g) < 0) && decide (hi (twoN m2 C2 g) < 0)
  | .P u e σ τ k k' ma mb, rc, hr, wc, hw =>
      let r : A3 := ⟨rc, hr, 0, 0⟩
      let w : A3 := ⟨wc, 0, hw, 0⟩
      let M := geoM r w
      let g := geo r w (uEnc M u e)
      uOK M u e && decide (0 < k) && decide (0 < k') && decide (S * S ≤ k * k') && decide (3 * S ≤ ma)
        && decide (S ≤ mb) && decide (5 * S * S ≤ ma * mb)
        && pdOK m1 C1 g σ τ k k' ma mb && pdOK m2 C2 g σ τ k k' ma mb

/-- All leaves are excluded cells. -/
def onlyN : T → Bool
  | .R l r => onlyN l && onlyN r
  | .W l r => onlyN l && onlyN r
  | .N _ _ => true
  | .P _ _ _ _ _ _ _ _ => false

/-- `C / S` is at most `1/25` plus the minimum over `0 < x < 1` of
`(1 - m/S) (x² + 2/x) + (m/S) ((1-x)² + 2/(1-x))`, tested by the tangent line at `x = p/S`. -/
def critOK (m C p : Int) : Bool :=
  let q := S - p
  let V := (S - m) * (p ^ 3 + 2 * S ^ 3) * q + m * (q ^ 3 + 2 * S ^ 3) * p
  let W := (S - m) * (p ^ 3 - S ^ 3) * q ^ 2 - m * (q ^ 3 - S ^ 3) * p ^ 2
  decide (0 ≤ m) && decide (m ≤ S) && decide (0 < p) && decide (0 < q) && decide (3 * m < C)
    && decide (25 * C * S ^ 2 * p ^ 2 * q ^ 2 + 50 * S * ab W ≤ 25 * V * p * q + S ^ 3 * p ^ 2 * q ^ 2)

/-- The complete test for mass ratios between `m2/S` and `m1/S`, with `R = 2h/S`. -/
def certOK (m1 C1 p1 m2 C2 p2 h : Int) (t b : T) : Bool :=
  critOK m1 C1 p1 && critOK m2 C2 p2 && decide (0 < h) && onlyN b
    && chk m1 C1 m2 C2 t h h 0 S && chk m1 C1 m2 C2 b (2 * h) 0 0 S

end BirkhoffGlobalSection.StripCheck
