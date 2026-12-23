import N18.Radial.ChartTinyDeltaDual

namespace N18.Radial.TinyNative.Delta


def collect (v : Vec) :=
  ((List.finRange 22).filter (fun i => decide (0 < v i))).map (fun i => (i,v i))

def make (v : Vec) (q : Weights) (w : Row Rat) : Envelope :=
  ⟨collect v,q,w⟩

def crest (D : Key → Node) (s b : Bool) (l u : Rat) (i : Key) :=
  let k := D i
  if (s,b) = (k.s,k.b) ∧ k.l ≤ u ∧ l ≤ k.r then Cap.crest D s b l u i else 0

/-- Maximum price per unit of height using the exact locations of
the first nine northern knots. -/
def radial (D : Key → Node) (e : Envelope) (p : Values) :=
  (e.caps.map fun u =>
    let k := (D u.1).m
    if 0 < k then e.weights.price (p.get u.1) / k else 0).foldr max 0

def debit (D : Key → Node) (e : Envelope) (p : Values) (l : Rat) :=
  let r := radial D e p
  if 0 < l then min r (max 0 (e.upper p / l)) else r

end N18.Radial.TinyNative.Delta
