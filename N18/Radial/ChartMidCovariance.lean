import N18.Radial.ChartMidPairSum
import N18.Radial.ChartMidPivot

namespace N18.Radial.MidCalc
open N18.Radial.Fast


open N18.Interpolation.Shells.Moment

/-- The support of an affine image of a unit ball uses only its center
and the matrix of pairwise inner products of its linear rows. -/
structure Affine where
  center : Cache 8 Int
  cov : Cache 8 (Cache 8 Int)

def mag (x : Int) := if x < 0 then -x else x
def rootUp (x : Int) : Int := Int.ofNat (Nat.sqrt x.toNat) + 1
def priceUnit : Int := 17592186044416
def priceDen : Int := 281474976710656

namespace Affine

def ofRows {k : Nat} (T : Block 8 (k+1)) : Affine :=
  let B := materialize T
  ⟨cache (fun i => B i 0),
    cache (fun i => cache (fun j =>
      sumI (n:=k) (fun u => B i u.succ * B j u.succ)))⟩

@[inline] def dot (A : Affine) (i j : Fin 8) := (A.cov.get i).get j

def reach (A : Affine) (i : Fin 8) :=
  mag (A.center.get i) + rootUp (A.dot i i)

def offset (A : Affine) (v : Words 8) :=
  sumI fun i => A.center.get i * v i

def square (A : Affine) (v : Words 8) :=
  sumI fun i => v i * sumI fun j => A.dot i j * v j

def support (A : Affine) (v : Words 8) (flip : Bool) :=
  let a := A.offset v
  let b := rootUp (A.square v)
  Neg.neg ((-(if flip then -a else a) - b) / unit)

end Affine

end N18.Radial.MidCalc
