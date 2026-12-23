import Init

namespace N18.Radial.Fast.FixedAngle

def unit : Nat := 144115188075855872

structure State where
  re : Int
  im : Int
  x : Int
  y : Int
  den : Nat

/-- Compute the Taylor sum and its next term over the same positive denominator. -/
def series (a : Int) : Nat → State
  | 0 => ⟨0,0,1,0,1⟩
  | n+1 =>
    let p := series a n
    let k := (n+1)*unit
    ⟨(p.re+p.x)*k,(p.im+p.y)*k,-p.y*a,p.x*a,p.den*k⟩

def corners (a : Int) :=
  let p := series a 40
  (p.im*unit / p.den,p.re*unit / p.den)

end N18.Radial.Fast.FixedAngle
