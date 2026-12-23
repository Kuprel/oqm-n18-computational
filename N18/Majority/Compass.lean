import N18.Majority.Data
import N18.Harmonic.Phys
import N18.Harmonic.Tiny

/-!
# Checks of the two trigonometric moments

There are 4m nodes around a full circle. The stored half consists of
the odd multiples of π/(4m) between 0 and π. For the two coordinates
we multiply through by the denominators of the exact correction factors.
-/
namespace N18.Majority.Compass
open Harmonic (U Ray)
open Harmonic.Angle (cosine B)
open Harmonic.Tiny (X Y)

def accurate (x c q r s : Int) : Bool :=
  let v := 3*q*c*U*100000 - x*100004*(2*r+B)*s
  let margin : Int := 2*(B:Int)^2*100000
  decide (-margin ≤ v ∧ v ≤ margin)

def aligned (m : Nat) (rs : List Ray) : Bool :=
  let q := cosine m 1
  let r := cosine m 2
  decide (500 ≤ m ∧ m ≤ 4096 ∧ rs.length = 2*m) &&
    rs.zipIdx.all fun z =>
      let i := 2*z.2+1
      decide (z.1.x ≤ 2*U ∧ z.1.y ≤ 2*U) &&
        accurate (X z.1) (cosine m i) q r B &&
        accurate (Y z.1) (cosine m (2*i)) B r r

def check (g : Spec) :=
  aligned (g.north.length/2) g.north && aligned (g.south.length/2) g.south

end N18.Majority.Compass
