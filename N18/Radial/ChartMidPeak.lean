import N18.Radial.ChartMidHints
import N18.Radial.ChartMidRaster

namespace N18.Radial.MidCalc
open N18.Radial.Fast


structure Peak where
  lo : Int
  hi : Int

namespace Peak

def join (a b : Peak) : Peak := ⟨min a.lo b.lo,max a.hi b.hi⟩

def eval (p : Track) (s : Bool) (z : Int) := p.get s false + product z (p.get s true)

def shot (p : Track) (s : Bool) (a b : Int) :=
  let l := eval p s a
  let r := eval p s b
  Peak.mk (min l r) (max l r)

def scan (R : Raster) (c s : Bool) (a b : Int) (j : Nat) : Nat → Peak
  | 0 => shot (R.read c j) s a b
  | n+1 => (scan R c s a b j n).join (shot (R.read c (j+n+1)) s a b)

end Peak

end N18.Radial.MidCalc
