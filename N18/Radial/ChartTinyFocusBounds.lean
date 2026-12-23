import N18.Radial.ChartTinyFocusCharge
import N18.Radial.ChartTinyDeltaVane

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

/-- Signed slopes over the small longitudinal interval kept on the panel.
The three pieces are the Bernstein coefficients in longitude squared. -/
def faces (v : Axis → Rat) (y : Word) (k : Key) : Row Rat :=
  Vector.ofFn fun j => Vane.roof y (v (k,true,j)) (v (k,false,j))

def bill (v : Axis → Rat) (P : Vane.Pane) :=
  Envelope.bound (P.e.caps.map fun u => (u.2,P.e.weights.price (faces v P.y u.1)))

def shape (q : Weights) (j : Fin 3) :=
  if j = 0 then (1-q.low)^2/2
  else if j = 1 then min (1/4) (q.high*(1-q.low))
  else q.high^2/2

def side (y : Word) (b : Bool) :=
  if b then 1+rat y.b else 1-rat y.a

def height (P : Vane.Pane) (i : Axis) :=
  max 0 (Envelope.height P.e.caps i.1 * side P.y i.2.1 * shape P.e.weights i.2.2)

def pane (D : Key → Node) (B : Cell) (P : Position) : Vane.Pane :=
  let v := stash (P.roof D B.p.b)
  ⟨make v.val P.weights (Vector.replicate 3 0),Vane.longitude P⟩

end N18.Radial.TinyNative.Delta.Shifted
