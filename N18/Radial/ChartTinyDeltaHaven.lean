import N18.Radial.ChartTinyDeltaBeacon

namespace N18.Radial.TinyNative.Delta.Haven
open Quick Current Directed Moor
open Port (Line)

@[inline] def crossing (d : Nat) (a b : Line) (j : Fin 3) (p : Piece) :=
  let x := Port.price p.part.y a
  let y := Port.price p.part.y b
  let s := if y ≤ x then y*d+p.left*(x-y) else x*d+p.right*(y-x)
  2 * s * p.part.mass.get j

@[inline] def price (d : Nat) (e : Int) (ps : List Piece) (f g : Row Line) (j : Fin 3) (t : Moor.Tile) :=
  let a := f.get j
  let b := g.get j
  let z := t.knots.get j
  if t.good && decide (0 ≤ low t b ∧ high t a ≤ e ∧ 0 ≤ low t a ∧ high t b ≤ e) then
    if decide (0 ≤ low t ⟨a.offset-b.offset,a.slope-b.slope⟩) then z.pay d a b true
    else if decide (0 ≤ low t ⟨b.offset-a.offset,b.slope-a.slope⟩) then z.pay d b a false
    else ps.foldl (fun v p => v + crossing d a b j p) 0
  else ps.foldl (fun v p => v + Port.pair d e p.part p.left f p.right g j) 0

def total (d : Nat) (e : Int) (m : Index Int) (w : Shelf Port.Line) (v : Int) : Moor.Batch → Int
  | .one p => Beacon.add d e m w v p
  | .many i k ps t =>
    let f := w.get i
    let g := w.get k
    v + (price d e ps f g 0 t + price d e ps f g 1 t + price d e ps f g 2 t)

@[noinline] def quote (d : Nat) (m : Index Int) (ps : List Moor.Batch) :=
  let w := Port.book m
  let z := ps.foldl (total d (100*Current.unit d) m w) 0
  (z : Rat) / (Current.finalUnit d : Rat)

def choose (d : Nat) (M : Grid) (ps : List Moor.Batch) (b : Bool) : Values :=
  create fun i => if 1 ≤ i.1.val ∧ i.1.val ≤ 8 then
    quote d (M.get (i.1,b,i.2.2)) ps else 0

@[noinline] def prepare (U : Cells) (ps : List Vane.Pane) : Pair :=
  let d := common (numbers U ps)
  let M := grid d U
  let xs := Moor.bunch d (ps.map (slice d))
  ⟨choose d M xs true,choose d M xs false⟩

end N18.Radial.TinyNative.Delta.Haven
