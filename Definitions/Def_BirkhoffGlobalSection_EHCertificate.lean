import Mathlib

/-!
# A finite test on boxes of parameters

Fixed-point affine arithmetic in three noise symbols, scale `2^24`, two explicit polynomial positivity tests on a
three-dimensional box (one for each of two charts), and a Boolean test on subdivision trees.

First chart `(h, t, S)`: `h` is twice the distance from the inner Lagrange point to the midpoint of the primaries,
`cos x₂ = h + (1 - h) t` and `cosh x₁ = 1 + (1 - h) S t²` in elliptic-hyperbolic coordinates `(x₁, x₂)`.
Second chart `(u, W, E)`: `h = 1 - E u²`, `cosh x₁ = 1 + (1 - h) (1 - u)`, `cos x₂ = 1 - (1 - h) W u²`.
-/

namespace BirkhoffGlobalSection.EHCheck

/-- `c + x d₁ + y d₂ + z d₃ ± e`, all scaled by `2^24`. -/
structure F3 where
  c : Int
  x : Int
  y : Int
  z : Int
  e : Nat

namespace F3

/-- Total radius. -/
def rad (A : F3) : Nat := Nat.add (Nat.add (Int.natAbs A.x) (Int.natAbs A.y)) (Nat.add (Int.natAbs A.z) A.e)
/-- Integer constant. -/
def cst (n : Int) : F3 := ⟨Int.mul n 16777216, 0, 0, 0, 0⟩
/-- Constant given by its scaled value. -/
def raw (n : Int) : F3 := ⟨n, 0, 0, 0, 0⟩
/-- Sum with an integer constant. -/
def ac (n : Int) (A : F3) : F3 := ⟨Int.add (Int.mul n 16777216) A.c, A.x, A.y, A.z, A.e⟩
/-- Sum. -/
def add (A B : F3) : F3 :=
  ⟨Int.add A.c B.c, Int.add A.x B.x, Int.add A.y B.y, Int.add A.z B.z, Nat.add A.e B.e⟩
/-- Difference. -/
def sub (A B : F3) : F3 :=
  ⟨Int.sub A.c B.c, Int.sub A.x B.x, Int.sub A.y B.y, Int.sub A.z B.z, Nat.add A.e B.e⟩
/-- Integer multiple. -/
def isc (n : Int) (A : F3) : F3 :=
  ⟨Int.mul n A.c, Int.mul n A.x, Int.mul n A.y, Int.mul n A.z, Nat.mul (Int.natAbs n) A.e⟩
/-- Division by `2^24`, rounded down. -/
def dv (n : Int) : Int := Int.shiftRight n 24
/-- Product, with rounding error. -/
def mul (A B : F3) : F3 :=
  ⟨dv (Int.mul A.c B.c), dv (Int.add (Int.mul A.c B.x) (Int.mul B.c A.x)),
    dv (Int.add (Int.mul A.c B.y) (Int.mul B.c A.y)), dv (Int.add (Int.mul A.c B.z) (Int.mul B.c A.z)),
    Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul (Int.natAbs A.c) B.e) (Nat.mul (Int.natAbs B.c) A.e))
      (Nat.mul (rad A) (rad B))) 16777216) 5⟩
/-- Boolean comparison. -/
def ilt (a b : Int) : Bool := decide (a < b)
/-- Certified positive. -/
def pos (A : F3) : Bool := ilt (rad A) A.c
/-- Certified negative. -/
def neg (A : F3) : Bool := ilt (Int.add A.c (rad A)) 0
/-- Certified nonnegative. -/
def nn (A : F3) : Bool := decide ((rad A : Int) ≤ A.c)
/-- Scaled upper bound for the inverse of a positive constant. -/
def inv (l : Int) : Int := 281474976710656 / l + 1

end F3

open F3

/-- Test that the position function is negative on a cell of the first chart. -/
def nu1 (h t S : F3) : Bool :=
  let h2 := (mul h h)
  let w := (ac 17 (mul h2 (ac (-2) h2)))
  let r := (ac 49 (mul h2 (ac (-2) h2)))
  let q0 := (ac 7 (mul h2 (ac 10 (isc (-1) h2))))
  let hp := (ac 1 h)
  let hm := (ac (-1) h)
  let t2 := (mul t t)
  let S2 := (mul S S)
  let S3 := (mul S2 S)
  let z := (ac 119 (mul h2 (ac 26 (isc (-1) h2))))
  let u7 := (ac 31 (mul h2 (ac 18 (isc (-1) h2))))
  let Sh := (mul S hp)
  let hw := (mul h2 w)
  let mw := (mul hm w)
  let mq := (mul hm q0)
  let y5 := (mul hp (ac 77 (mul h2 (ac (-34) (isc 5 h2)))))
  let y4 := (ac 14 (mul h2 (ac 37 (mul h2 (ac (-4) h2)))))
  let nu0 := (mul hp (sub z (isc 2 (mul Sh r))))
  let nua := (add (isc 2 (sub (isc 3 (mul Sh w)) u7)) (mul t2 (sub (isc 2 (mul S (add (isc 3 (mul S w)) mw))) (isc 2 (mul t2 (mul S3 mw))))))
  let nub := (add (sub (sub mq (mul S2 y5)) (isc 6 (mul S hw))) (mul t2 (sub (isc 2 (mul S3 y4)) (mul t2 (mul S2 (mul S2 mq))))))
  let nu := (add nu0 (mul t (add (mul h nua) (mul t nub))))
  neg nu

/-- Test that the position function is negative on a cell of the second chart. -/
def nu2 (u W E : F3) : Bool :=
  let u2 := (mul u u)
  let B := (mul W u2)
  let e := (mul E u2)
  let Q0 := (cst 384)
  let Q1 := (add (ac (-192) (isc 96 u)) (mul u (add (mul W (add (isc (-96) B) (ac 96 (isc (-96) u)))) (mul E (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (add (mul B (mul B (ac 2 (isc (-2) u)))) (ac (-2) (mul u (ac 6 (mul u (ac (-6) (isc 2 u)))))))) (add (mul B (add (mul B (add (isc (-1) B) (ac (-8) (isc 10 u)))) (ac (-7) (isc 6 u)))) (ac 4 (mul u (ac (-18) (mul u (ac 24 (isc (-10) u))))))))) (add (mul B (add (mul B (add (isc 4 B) (ac 10 (isc (-16) u)))) (ac 30 (isc (-30) u)))) (ac 16 (mul u (ac (-12) (mul u (ac (-18) (isc 16 u))))))))) (add (mul B (add (mul B (add (isc 4 B) (ac (-8) (isc 8 u)))) (ac (-60) (isc 48 u)))) (ac (-32) (mul u (ac 72 (mul u (ac (-24) (isc (-8) u))))))))) (add (mul B (add (mul B (add (isc (-16) B) (ac 8 (isc (-32) u)))) (ac 104 (isc (-24) u)))) (ac (-32) (mul u (ac 48 (mul u (ac (-72) (isc 32 u))))))))) (add (mul B (add (mul B (add (isc 16 B) (ac 64 (isc 32 u)))) (ac (-240) (isc 96 u)))) (ac (-128) (mul u (ac 96 (mul u (isc (-32) u)))))))))))
  let R0 := (cst 64)
  let R1 := (add (ac (-256) (mul u (ac 336 (mul u (ac (-32) (isc (-16) u)))))) (mul u (mul E (add (mul e (add (mul e (add (mul e (ac 4 (mul u (ac (-12) (mul u (ac 13 (mul u (ac (-6) u)))))))) (ac (-8) (mul u (ac 32 (mul u (ac (-42) (mul u (ac 22 (isc (-4) u)))))))))) (mul u (mul u (ac (-12) (mul u (ac 16 (isc (-4) u)))))))) (ac (-32) (mul u (ac 96 (mul u (ac (-56) (mul u (ac (-40) (isc 16 u))))))))))))
  let nu0 := (ac 288 (isc (-1) (add (mul W Q0) (mul E R0))))
  let nu1 := (ac (-96) (isc (-1) (add (mul W Q1) (mul E R1))))
  let nu := (add nu0 (mul u nu1))
  neg nu

/-- Positivity test on a cell of the first chart, with multipliers `l1, k1, l2, k2`. -/
def cell1 (h t S l1 k1 l2 k2 : F3) : Bool :=
  let h2 := (mul h h)
  let w := (ac 17 (mul h2 (ac (-2) h2)))
  let r := (ac 49 (mul h2 (ac (-2) h2)))
  let q0 := (ac 7 (mul h2 (ac 10 (isc (-1) h2))))
  let hp := (ac 1 h)
  let hm := (ac (-1) h)
  let t2 := (mul t t)
  let S2 := (mul S S)
  let S3 := (mul S2 S)
  let z := (ac 119 (mul h2 (ac 26 (isc (-1) h2))))
  let u7 := (ac 31 (mul h2 (ac 18 (isc (-1) h2))))
  let Sh := (mul S hp)
  let hw := (mul h2 w)
  let mw := (mul hm w)
  let mq := (mul hm q0)
  let y5 := (mul hp (ac 77 (mul h2 (ac (-34) (isc 5 h2)))))
  let y4 := (ac 14 (mul h2 (ac 37 (mul h2 (ac (-4) h2)))))
  let nu0 := (mul hp (sub z (isc 2 (mul Sh r))))
  let nua := (add (isc 2 (sub (isc 3 (mul Sh w)) u7)) (mul t2 (sub (isc 2 (mul S (add (isc 3 (mul S w)) mw))) (isc 2 (mul t2 (mul S3 mw))))))
  let nub := (add (sub (sub mq (mul S2 y5)) (isc 6 (mul S hw))) (mul t2 (sub (isc 2 (mul S3 y4)) (mul t2 (mul S2 (mul S2 mq))))))
  let P0 := (mul hp (mul hp r))
  let va := (sub (mul t2 (add (mul w (sub (mul S (ac (-21) (isc 3 h2))) hm)) (mul t2 (sub (mul (mul S mw) (add (isc 27 S) hm)) (isc 9 (mul t2 (mul S3 (mul hm mw)))))))) (isc 3 (mul hp w)))
  let vb := (add (add (mul S (mul hp (ac 280 (mul h2 (ac (-153) (mul h2 (ac 18 (isc (-1) h2)))))))) (isc 3 hw)) (mul t2 (sub (mul t2 (sub (mul S3 (mul hm (ac 224 (mul h2 (ac 473 (mul h2 (ac (-50) (isc 9 h2)))))))) (isc 8 (mul t2 (mul S2 (mul S2 (mul hm mq))))))) (mul S (add (mul S (ac 56 (mul h2 (ac 777 (mul h2 (ac (-138) (isc 25 h2))))))) (isc 3 (mul h2 mw)))))))
  let W0 := (isc (-1) (mul hp (mul hp z)))
  let wa := (add (isc 3 (mul hp (ac 181 (mul h2 (ac 62 (isc (-1) (isc 3 h2))))))) (mul t2 (sub (sub (mul t2 (sub (mul t2 (mul S3 (mul hm mw))) (isc 3 (mul (mul S mw) (add S (isc 3 hm)))))) (mul S (ac (-153) (mul h2 (ac 477 (mul h2 (ac (-63) (isc 27 h2)))))))) (mul hm (ac (-377) (mul h2 (ac (-302) (isc 23 h2))))))))
  let wb := (add (ac 280 (add (isc 9 (mul Sh hw)) (mul h2 (ac (-633) (mul h2 (ac (-390) (isc 23 h2))))))) (mul t2 (sub (sub (add (isc 3 (mul S2 hw)) (isc 27 (mul S (mul h2 mw)))) (isc 8 (mul hm mq))) (mul t2 (mul S3 (mul h2 mw))))))
  let pa := (sub (mul t2 (sub (isc 6 (mul t2 (mul S2 mw))) (isc 2 (add (isc 6 (mul S w)) mw)))) (isc 6 (mul hp w)))
  let pb := (add (add (isc 2 (mul S y5)) (isc 6 hw)) (mul t2 (sub (isc 4 (mul t2 (mul S3 mq))) (isc 6 (mul S2 y4)))))
  let p0 := (isc 2 P0)
  let Q0 := (isc 2 (mul hp z))
  let qa := (add (isc 6 (sub (mul Sh w) u7)) (mul t2 (sub (isc 6 (mul S (add (mul S w) mw))) (isc 2 (mul t2 (mul S3 mw))))))
  let qb := (sub (isc 4 mq) (isc 12 (mul S hw)))
  let X := (mul (isc 3 w) (add (sub hp (isc 2 (mul t h))) (mul t2 (sub (add (isc 2 S) hm) (mul t2 (mul S2 hm))))))
  let nu := (add nu0 (mul t (add (mul h nua) (mul t nub))))
  let V11 := (add P0 (mul t (add (mul h va) (mul t vb))))
  let V22 := (add W0 (mul t (add (mul h wa) (mul t wb))))
  let p := (add p0 (mul t (add (mul h pa) (mul t pb))))
  let q := (add Q0 (mul t (add (mul h qa) (mul t qb))))
  let g2 := (add hp (mul t (sub (mul t hm) (isc 2 h))))
  let g := (ac 2 (isc (-1) (mul t2 (mul S hm))))
  let q2 := (mul q q)
  let Sp := (mul S (mul p p))
  let m11 := (add (isc 4 (mul nu V11)) (mul g Sp))
  let m22 := (add (isc 4 (mul nu V22)) (mul g2 q2))
  let c1 := (isc 4 (mul V11 V22))
  let c2 := (add (isc 4 (mul nu0 V22)) (mul g2 q2))
  let c3 := (add (isc 4 (mul nu0 P0)) (mul g Sp))
  let c4 := (mul P0 q2)
  let c5 := (mul P0 (mul hp (add q Q0)))
  let c6 := (mul (isc 2 S) (mul W0 (add p p0)))
  let tail := (mul (mul X (mul S (mul g g2))) (add (isc 2 (mul p q)) (isc 4 (mul t (mul nu (mul h X))))))
  let a := (ac 1 (isc (-1) (mul hm (mul S t2))))
  let b := (sub h (mul t hm))
  let e2 := (isc 2 (add (mul l2 (mul q0 g2)) (mul k2 nu)))
  let e1 := (isc 2 (mul a (add (mul l1 (mul q0 (mul S g))) (mul k1 nu))))
  let Y := (mul e2 m11)
  let F1 := (sub (sub (add (add (sub (add (add (mul c1 nua) (mul c2 va)) (mul c3 wa)) (isc 2 c4)) (mul c5 qa)) (mul c6 pa)) tail) Y)
  let F2 := (sub (add (add (sub (add (add (add (add (mul c1 nub) (mul c2 vb)) (mul c3 wb)) (mul hm c4)) (mul c5 qb)) (mul (mul W0 Sp) (mul S hm))) (mul c6 pb)) (mul hm Y)) (mul e1 (sub m22 (mul (isc 4 (mul t nu)) (mul b e2)))))
  let M := (sub m11 (isc 4 (mul nu (mul t2 e1))))
  let e := (ac 1 (isc (-1) h))
  let s1 := (ac 1 (isc (-1) (isc 2 (mul e g2))))
  let G := (mul S g)
  let tG := (mul t2 G)
  let s2 := (ac 1 (isc 2 (mul e tG)))
  let tq := (mul t q)
  let ab := (mul a b)
  let J := (add (add (add (add (isc 4 (mul (mul t2 (mul nu nu)) (mul s1 s2))) (isc 4 (mul nu (add (mul (mul s1 (mul a tG)) p) (mul (mul s2 (mul b g2)) tq))))) (mul (mul Sp g) (sub (mul tG s1) (mul e (mul g2 g2))))) (mul (mul g2 q2) (add (mul g2 s2) (mul e (mul tG tG))))) (isc 2 (mul (mul ab (mul G g2)) (mul p tq))))
  let F := (add (mul h F1) (mul t F2))
  ((pos M).and (pos J)).and (((pos F1).and (pos F2)).or (pos F))

/-- Positivity test on a cell of the second chart, with multipliers `l1, k1, l2, k2`. -/
def cell2 (u W E l1 k1 l2 k2 : F3) : Bool :=
  let u2 := (mul u u)
  let B := (mul W u2)
  let e := (mul E u2)
  let Q0 := (cst 384)
  let Q1 := (add (ac (-192) (isc 96 u)) (mul u (add (mul W (add (isc (-96) B) (ac 96 (isc (-96) u)))) (mul E (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (add (mul B (mul B (ac 2 (isc (-2) u)))) (ac (-2) (mul u (ac 6 (mul u (ac (-6) (isc 2 u)))))))) (add (mul B (add (mul B (add (isc (-1) B) (ac (-8) (isc 10 u)))) (ac (-7) (isc 6 u)))) (ac 4 (mul u (ac (-18) (mul u (ac 24 (isc (-10) u))))))))) (add (mul B (add (mul B (add (isc 4 B) (ac 10 (isc (-16) u)))) (ac 30 (isc (-30) u)))) (ac 16 (mul u (ac (-12) (mul u (ac (-18) (isc 16 u))))))))) (add (mul B (add (mul B (add (isc 4 B) (ac (-8) (isc 8 u)))) (ac (-60) (isc 48 u)))) (ac (-32) (mul u (ac 72 (mul u (ac (-24) (isc (-8) u))))))))) (add (mul B (add (mul B (add (isc (-16) B) (ac 8 (isc (-32) u)))) (ac 104 (isc (-24) u)))) (ac (-32) (mul u (ac 48 (mul u (ac (-72) (isc 32 u))))))))) (add (mul B (add (mul B (add (isc 16 B) (ac 64 (isc 32 u)))) (ac (-240) (isc 96 u)))) (ac (-128) (mul u (ac 96 (mul u (isc (-32) u)))))))))))
  let R0 := (cst 64)
  let R1 := (add (ac (-256) (mul u (ac 336 (mul u (ac (-32) (isc (-16) u)))))) (mul u (mul E (add (mul e (add (mul e (add (mul e (ac 4 (mul u (ac (-12) (mul u (ac 13 (mul u (ac (-6) u)))))))) (ac (-8) (mul u (ac 32 (mul u (ac (-42) (mul u (ac 22 (isc (-4) u)))))))))) (mul u (mul u (ac (-12) (mul u (ac 16 (isc (-4) u)))))))) (ac (-32) (mul u (ac 96 (mul u (ac (-56) (mul u (ac (-40) (isc 16 u))))))))))))
  let qq1 := (add (ac (-192) (isc 96 u)) (mul u (add (mul W (add (isc (-288) B) (ac 192 (isc (-192) u)))) (mul E (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (add (mul B (mul B (ac 6 (isc (-6) u)))) (ac (-2) (mul u (ac 6 (mul u (ac (-6) (isc 2 u)))))))) (add (mul B (add (mul B (add (isc (-4) B) (ac (-24) (isc 30 u)))) (ac (-14) (isc 12 u)))) (ac 4 (mul u (ac (-18) (mul u (ac 24 (isc (-10) u))))))))) (add (mul B (add (mul B (add (isc 16 B) (ac 30 (isc (-48) u)))) (ac 60 (isc (-60) u)))) (ac 16 (mul u (ac (-12) (mul u (ac (-18) (isc 16 u))))))))) (add (mul B (add (mul B (add (isc 16 B) (ac (-24) (isc 24 u)))) (ac (-120) (isc 96 u)))) (ac (-32) (mul u (ac 72 (mul u (ac (-24) (isc (-8) u))))))))) (add (mul B (add (mul B (add (isc (-64) B) (ac 24 (isc (-96) u)))) (ac 208 (isc (-48) u)))) (ac (-32) (mul u (ac 48 (mul u (ac (-72) (isc 32 u))))))))) (add (mul B (add (mul B (add (isc 64 B) (ac 192 (isc 96 u)))) (ac (-480) (isc 192 u)))) (ac (-128) (mul u (ac 96 (mul u (isc (-32) u)))))))))))
  let qq := (ac 384 (mul u qq1))
  let Qu := (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (add (mul B (isc (-2) B)) (ac 6 (mul u (ac (-12) (isc 6 u)))))) (add (mul B (ac 6 (isc 10 B))) (ac (-18) (mul u (ac 48 (isc (-30) u))))))) (add (mul B (ac (-30) (isc (-16) B))) (ac (-12) (mul u (ac (-36) (isc 48 u))))))) (add (mul B (ac 48 (isc 8 B))) (ac 72 (mul u (ac (-48) (isc (-24) u))))))) (add (mul B (ac (-24) (isc (-32) B))) (ac 48 (mul u (ac (-144) (isc 96 u))))))) (add (mul B (ac 96 (isc 32 B))) (ac 96 (mul u (isc (-96) u)))))) (add (isc (-96) B) (ac (-192) (isc 192 u))))
  let Ru := (add (mul e (add (mul e (add (mul e (add (mul e (ac (-12) (mul u (ac 26 (mul u (ac (-18) (isc 4 u))))))) (ac 32 (mul u (ac (-84) (mul u (ac 66 (isc (-16) u)))))))) (mul u (ac (-24) (mul u (ac 48 (isc (-16) u))))))) (ac 96 (mul u (ac (-112) (mul u (ac (-120) (isc 64 u)))))))) (ac (-256) (mul u (ac 672 (mul u (ac (-96) (isc (-64) u)))))))
  let nA21 := (ac (-576) (mul u (add (isc (-192) W) (mul E (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (mul B (ac 12 (isc (-12) u)))) (add (mul B (ac (-48) (isc 60 u))) (ac (-26) (mul u (ac 36 (isc (-12) u))))))) (add (mul B (ac 36 (isc (-96) u))) (ac 84 (mul u (ac (-132) (isc 48 u))))))) (add (mul B (ac 48 (isc 48 u))) (ac 24 (mul u (ac (-96) (isc 48 u))))))) (add (mul B (ac 144 (isc (-192) u))) (ac 112 (mul u (ac 240 (isc (-192) u))))))) (add (mul B (isc 192 u)) (ac (-672) (mul u (ac 192 (isc 192 u))))))))))
  let nA2 := (ac 576 (mul u nA21))
  let gm1 := (ac (-2) (mul u (mul E (ac 1 (mul u (ac (-2) u))))))
  let gm := (ac 2 (mul u gm1))
  let nBB := (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (mul B (ac (-12) (isc 12 u)))) (add (mul B (add (isc 12 B) (ac 48 (isc (-60) u)))) (ac 14 (isc (-12) u))))) (add (mul B (add (isc (-48) B) (ac (-60) (isc 96 u)))) (ac (-60) (isc 60 u))))) (add (mul B (add (isc (-48) B) (ac 48 (isc (-48) u)))) (ac 120 (isc (-96) u))))) (add (mul B (add (isc 192 B) (ac (-48) (isc 192 u)))) (ac (-208) (isc 48 u))))) (add (mul B (add (isc (-192) B) (ac (-384) (isc (-192) u)))) (ac 480 (isc (-192) u))))) (add (isc 576 B) (ac (-192) (isc 192 u))))
  let x := (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (add (mul e (add (mul B (isc 3 B)) (ac (-3) (mul u (ac 6 (isc (-3) u)))))) (add (mul B (ac (-6) (isc (-15) B))) (ac 9 (mul u (ac (-24) (isc 15 u))))))) (add (mul B (ac 30 (isc 24 B))) (ac 6 (mul u (ac 18 (isc (-24) u))))))) (add (mul B (ac (-48) (isc (-12) B))) (ac (-36) (mul u (ac 24 (isc 12 u))))))) (add (mul B (ac 24 (isc 48 B))) (ac (-24) (mul u (ac 72 (isc (-48) u))))))) (add (mul B (ac (-96) (isc (-48) B))) (ac (-48) (mul u (isc 48 u)))))) (add (isc 96 B) (ac 96 (isc (-96) u))))
  let a := (ac 1 (mul e (ac 1 (isc (-1) u))))
  let b := (ac 1 (isc (-1) (mul e B)))
  let g2 := (ac 2 (isc (-1) (mul e B)))
  let q0 := (ac 16 (mul e (ac (-16) (mul e (ac 4 (mul e (ac 4 (isc (-1) e))))))))
  let nu0 := (ac 288 (isc (-1) (add (mul W Q0) (mul E R0))))
  let nu1 := (ac (-96) (isc (-1) (add (mul W Q1) (mul E R1))))
  let nu := (add nu0 (mul u nu1))
  let p1 := (ac (-288) (isc (-1) (add (mul W Qu) (mul E Ru))))
  let p := (ac 576 (mul u p1))
  let v1 := (sub (sub (mul a p) (mul gm1 nA2)) (isc 2 nA21))
  let v := (ac (-1152) (mul u v1))
  let w1 := (sub qq1 (mul u (add (mul W (mul g2 nBB)) (mul e (mul W qq)))))
  let w := (ac 384 (mul u w1))
  let Wg := (mul W g2)
  let q2 := (mul qq qq)
  let p2 := (mul p p)
  let pq := (mul p qq)
  let gW := (mul gm Wg)
  let vw := (mul v w)
  let T := (add (add (add (sub (add (sub (add (isc 2 (mul vw nu1)) (isc 2 (mul (mul nu0 w) v1))) (isc 2304 (mul nu0 w1))) (mul (mul Wg q2) v1)) (isc 2304 (mul W (mul (ac 384 qq) qq1)))) (isc 1152 (mul (mul (mul W e) (mul W u)) q2))) (mul (mul gm p2) w1)) (isc 384 (add (mul p2 gm1) (isc 2 (mul (ac 576 p) p1)))))
  let m11 := (add (isc 2 (mul nu v)) (mul gm p2))
  let m22 := (add (isc 2 (mul nu w)) (mul Wg q2))
  let e1 := (isc 2 (mul a (add (mul l1 (mul q0 gm)) (mul k1 nu))))
  let e2 := (isc 2 (mul b (add (mul l2 (mul q0 Wg)) (mul k2 nu))))
  let F := (add (sub (sub (sub T (mul gW (add (isc 4 (mul x pq)) (isc 8 (mul u (mul nu (mul x x))))))) (isc 2 (mul e1 m22))) (isc 2 (mul u (mul e2 m11)))) (isc 8 (mul u2 (mul nu (mul e1 e2)))))
  let M1 := (sub m11 (isc 4 (mul nu (mul u e1))))
  let M2 := (sub m22 (isc 4 (mul nu (mul u2 e2))))
  let uW := (mul u2 Wg)
  let s1 := (ac 1 (isc (-1) (isc 2 (mul e uW))))
  let s2 := (ac 1 (isc 2 (mul e gm)))
  let gp := (mul gm p2)
  let Wq := (mul Wg q2)
  let J := (add (add (add (add (isc 4 (mul (mul u2 (mul nu nu)) (mul s1 s2))) (isc 4 (mul nu (add (mul (mul s1 (mul a gm)) (mul u p)) (mul (mul s2 (mul b uW)) qq))))) (mul gp (sub (mul gm s1) (mul e (mul uW uW))))) (mul Wq (add (mul uW s2) (mul e (mul gm gm))))) (isc 2 (mul (mul (mul a b) gW) (mul u pq))))
  ((pos M1).or (pos M2)).and ((pos J).and ((pos (add F (isc 141557760 E))).or (pos (add (mul u F) (isc 56623104 E)))))

/-- Subdivision tree: halve one of the three sides (`X`, `Y`, `Z`), negative cell, irrelevant cell, positive cell with
two multipliers. -/
inductive T where
  | X (l r : T)
  | Y (l r : T)
  | Z (l r : T)
  | N
  | O
  | P (l1 l2 : Int)

/-- Test of a subdivision tree on the box with centre `(a, b, c)` and half-widths `(p, q, r)`, given tests for negative,
irrelevant and positive cells. -/
def chk (fN fO : F3 → F3 → F3 → Bool) (fP : F3 → F3 → F3 → F3 → F3 → F3 → F3 → Bool) :
    T → Int → Int → Int → Int → Int → Int → Bool
  | .X l r, a, p, b, q, c, s => decide (p % 2 = 0) && (chk fN fO fP l (a - p / 2) (p / 2) b q c s
      && chk fN fO fP r (a + p / 2) (p / 2) b q c s)
  | .Y l r, a, p, b, q, c, s => decide (q % 2 = 0) && (chk fN fO fP l a p (b - q / 2) (q / 2) c s
      && chk fN fO fP r a p (b + q / 2) (q / 2) c s)
  | .Z l r, a, p, b, q, c, s => decide (s % 2 = 0) && (chk fN fO fP l a p b q (c - s / 2) (s / 2)
      && chk fN fO fP r a p b q (c + s / 2) (s / 2))
  | .N, a, p, b, q, c, s => fN ⟨a, p, 0, 0, 0⟩ ⟨b, 0, q, 0, 0⟩ ⟨c, 0, 0, s, 0⟩
  | .O, a, p, b, q, c, s => fO ⟨a, p, 0, 0, 0⟩ ⟨b, 0, q, 0, 0⟩ ⟨c, 0, 0, s, 0⟩
  | .P l1 l2, a, p, b, q, c, s => ilt 0 l1 && ilt 0 l2 && fP ⟨a, p, 0, 0, 0⟩ ⟨b, 0, q, 0, 0⟩ ⟨c, 0, 0, s, 0⟩
      (raw l1) (raw (inv l1)) (raw l2) (raw (inv l2))

/-- Irrelevant cells of the first chart: `4 S > 5 - t²`, or `h ≥ 4/5`, `t ≥ 17/20` and `S t² ≥ 3/5`. -/
def out1 (h t S : F3) : Bool :=
  (pos (add (ac (-5) (isc 4 S)) (mul t t))).or
    ((nn (ac (-4) (isc 5 h))).and ((nn (ac (-17) (isc 20 t))).and (nn (ac (-3) (isc 5 (mul S (mul t t)))))))

/-- Irrelevant cells of the second chart: `5 E u² > 1`. -/
def out2 (u _ E : F3) : Bool := pos (ac (-1) (isc 5 (mul E (mul u u))))

/-- The test in the first chart. -/
def chk1 : T → Int → Int → Int → Int → Int → Int → Bool := chk nu1 out1 cell1

/-- The test in the second chart. -/
def chk2 : T → Int → Int → Int → Int → Int → Int → Bool := chk nu2 out2 cell2

end BirkhoffGlobalSection.EHCheck
