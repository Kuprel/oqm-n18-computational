import N18.Radial.ChartTinyDeltaLoft

namespace N18.Radial.TinyNative.Delta.Beacon
open Quick Current Directed

def three (d : Nat) (e x a y b z c : Int) :=
  let l := min (min (min e a) b) c
  let u := max (max (max 0 a) b) c
  min (u*d) (l*d + (Port.cut x a l + (Port.cut y b l + Port.cut z c l)))

@[inline] def triple (d : Nat) (e : Int) (p : Slice) (x : Int) (r : Row Port.Line)
    (y : Int) (s : Row Port.Line) (z : Int) (v : Row Port.Line) (j : Fin 3) :=
  let a := Port.price p.y (r.get j)
  let b := Port.price p.y (s.get j)
  let c := Port.price p.y (v.get j)
  2 * max 0 (three d e x a y b z c) * p.mass.get j

def add (d : Nat) (e : Int) (m : Index Int) (w : Shelf Port.Line) (t : Int) (p : Slice) :=
  match p.caps with
  | [(i,x),(k,y),(j,z)] =>
    let r := w.get i
    let s := w.get k
    let v := w.get j
    t + (triple d e p x r y s z v 0 + triple d e p x r y s z v 1 + triple d e p x r y s z v 2)
  | _ => Port.add d e m w t p

def total (d : Nat) (e : Int) (m : Index Int) (w : Shelf Port.Line) (v : Int) : Moor.Batch → Int
  | .one p => add d e m w v p
  | .many i k ps t =>
    let f := w.get i
    let g := w.get k
    v + (Moor.priceAt d e ps f g 0 t + Moor.priceAt d e ps f g 1 t + Moor.priceAt d e ps f g 2 t)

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

end N18.Radial.TinyNative.Delta.Beacon
