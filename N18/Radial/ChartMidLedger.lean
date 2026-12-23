import N18.Radial.ChartMidCovariance
import N18.Radial.ChartMidSummary

namespace N18.Radial.MidCalc
open N18.Radial.Fast


open N18.Interpolation.Shells.Moment

structure Ledger (n : Nat) where
  mat : Cache n (Cache n Int)
  vec : Cache n Int
  base : Int

namespace Ledger
variable {n : Nat}

@[inline] def K (P : Ledger n) (i j : Fin n) := (P.mat.get i).get j

def empty (n : Nat) : Ledger n :=
  let v := cache (n:=n) (fun _ => (0:Int))
  ⟨cache (fun _ => v),v,0⟩

def add (P Q : Ledger n) : Ledger n :=
  ⟨cache (fun i => cache fun j => P.K i j + Q.K i j),
   cache (fun i => P.vec.get i + Q.vec.get i),P.base+Q.base⟩

/-- S, D and W denote the three power-of-two scales for the Gram,
the envelope's quadratic coefficient and its center, respectively.
All integrated quadratic entries have a common denominator SDW². -/
def den := unit*priceDen*priceUnit*priceUnit

def lin (area d a : Int) (flip : Bool) :=
  (if flip then area*34359738368 else 0) +
    2 * (if flip then -d else d) * a

@[inline] def one (G : Matrix9) (i : Fin 9) :=
  get9 G i 1 + get9 G i 5

def integrate (G : Matrix9) (eps norm area d a : Int) (flip : Bool) : Ledger 9 :=
  let n := norm+priceUnit
  let b := lin area d a flip
  let t := a*d*d
  let k := a*priceUnit*priceUnit
  let q := b*priceUnit
  let c := t * (one G 1+one G 5) + eps * (a*n*n + 2*mag b*n + 4*t)
  ⟨cache (fun i => cache fun j => k*get9 G i j),cache (fun i => q*one G i),c⟩

end Ledger

end N18.Radial.MidCalc
