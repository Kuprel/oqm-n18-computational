import N18.Radial.ChartTinyFocusBounds

namespace N18.Radial.TinyNative.Delta.Meridian

/-- Price of an active primary site after subtracting a linear
multiple of its height. Keep this subtraction inside the knot sum. -/
def after (D : Key → Node) (P : Vane.Pane) (v : Axis → Rat) (s : Rat) :=
  Envelope.bound <| P.e.caps.map fun u => (u.2,
    P.e.weights.price (Shifted.faces v P.y u.1) - s * (D u.1).m)

def addFee (p w : Axis → Rat) (c : Rat) (i : Axis) := p i + c*w i

def corner (D : Key → Node) (P : Vane.Pane) (p w : Axis → Rat) (s c : Rat) :=
  after D P (addFee p w c) (s*c)

structure Band where
  P : Vane.Pane
  low : Rat
  high : Rat
  a : Rat
  b : Rat
  l : Rat
  r : Rat

def Band.bill (B : Band) (D : Key → Node) (p w : Axis → Rat) (h : Rat) :=
  max (corner D B.P p w (B.a+h) B.l) (corner D B.P p w (B.a+h) B.r)

def Band.ceiling (B : Band) (D : Key → Node) (p w : Axis → Rat) (s : Rat) :=
  let h := max 0 (min B.b s)
  let v := B.bill D p w h
  if 0 < B.a-h then min B.high (v/(B.a-h))
  else if v < (B.a-h)*B.high then B.low else B.high

def Band.limit (B : Band) (D : Key → Node) (p w : Axis → Rat) (s : Rat) :=
  min (B.ceiling D p w 0) (B.ceiling D p w s)

end N18.Radial.TinyNative.Delta.Meridian
