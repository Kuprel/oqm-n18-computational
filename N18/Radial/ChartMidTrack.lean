import N18.Radial.ChartMidFixed

namespace N18.Radial.MidCalc
open N18.Radial.Fast


/-- Four signed polynomials share a Chebyshev basis and a projection. -/
structure Track where
  pole : Int
  tangent : Int
  ring : Int
  tilt : Int

@[inline] def Track.get (p : Track) (s c : Bool) : Int :=
  if s then (if c then p.tangent else p.pole) else (if c then p.tilt else p.ring)

def tracks : List Int → List Int → List Int → List Int → List Track
  | a::as',b::bs,c::cs,d::ds => ⟨a,b,c,d⟩ :: tracks as' bs cs ds
  | _,_,_,_ => []

def single (x : Int) : List Int → Int → Int → Int
  | [],_,_ => 0
  | c::cs,a,b => product c a + single x cs b (2*product x b - a)

@[inline] def combine (c r : Track) (a : Int) : Track :=
  ⟨product c.pole a + r.pole,product c.tangent a + r.tangent,
   product c.ring a + r.ring,product c.tilt a + r.tilt⟩

def accumulate (x : Int) : List Track → Int → Int → Track
  | [],_,_ => ⟨0,0,0,0⟩
  | c::cs,a,b => combine c (accumulate x cs b (2*product x b-a)) a

def sample (p : List Track) (x : Int) : Track :=
  accumulate (clamp x) p unit (clamp x)

end N18.Radial.MidCalc
