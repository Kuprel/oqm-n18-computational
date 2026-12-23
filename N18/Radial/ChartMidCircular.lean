import N18.Radial.ChartMidFixed

namespace N18.Radial.MidCalc
open N18.Radial.Fast


/-- Running Taylor numerator and the next term of the complex exponential.
The common denominator after n steps is n! times the scale to power n. -/
structure Taylor where
  re : Int
  im : Int
  nr : Int
  ni : Int
  den : Int

@[inline] def Taylor.advance (p : Taylor) (x : Int) (n : Nat) : Taylor :=
  let m := (n+1:Int)*unit
  ⟨(p.re+p.nr)*m,(p.im+p.ni)*m, -p.ni*x,p.nr*x,p.den*m⟩

def taylor (x : Int) : Nat → Taylor
  | 0 => ⟨0,0,1,0,1⟩
  | n+1 => (taylor x n).advance x n

structure Circle where
  cos : Int
  sin : Int

def circular (x : Int) : Circle :=
  let p := taylor x 40
  ⟨clamp (p.re*unit/p.den),clamp (p.im*unit/p.den)⟩

end N18.Radial.MidCalc
