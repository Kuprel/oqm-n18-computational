import N18.Radial.ChartTinyDeltaInlet
import N18.Radial.ChartFirstInlandBounds

namespace N18.Radial.TinyNative.Delta

namespace Port
open Directed Quick

structure Line where
  offset : Int
  slope : Int

def line (a b : Int) : Line := ⟨(a+b)*radix,a-b⟩

def price (y : Fast.Word) (r : Line) : Int :=
  if r.slope = 0 then r.offset else
  r.offset + (if r.slope < 0 then min y.a y.b else max y.a y.b) * r.slope

@[noinline] def book (m : Index Int) : Shelf Line :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    line (m.get (i,true,j)) (m.get (i,false,j))

def cut (x a b : Int) := if a = b then 0 else x*(a-b)

def two (d : Nat) (e : Int) (x a y b : Int) :=
  let l := min (min e a) b
  let u := max (max 0 a) b
  min (u*d) (l*d + (cut x a l + cut y b l))

@[inline] def pair (d : Nat) (e : Int) (p : Current.Slice) (x : Int)
    (r : Row Line) (y : Int) (s : Row Line) (j : Fin 3) :=
  let a := price p.y (r.get j)
  let b := price p.y (s.get j)
  2 * max 0 (two d e x a y b) * p.mass.get j

def add (d : Nat) (e : Int) (m : Index Int) (w : Shelf Line) (t : Int) (p : Current.Slice) :=
  match p.caps with
  | [(i,x),(k,y)] =>
    let r := w.get i
    let s := w.get k
    t + (pair d e p x r y s 0 + pair d e p x r y s 1 + pair d e p x r y s 2)
  | _ => t + Current.part d m p

@[noinline] def quote (d : Nat) (m : Index Int) (ps : List Current.Slice) :=
  let w := book m
  let z := ps.foldl (add d (100*Current.unit d) m w) 0
  (z : Rat) / (Current.finalUnit d : Rat)

def choose (d : Nat) (M : Current.Grid) (ps : List Current.Slice) (b : Bool) : Values :=
  create fun i => if 1 ≤ i.1.val ∧ i.1.val ≤ 8 then
    quote d (M.get (i.1,b,i.2.2)) ps else 0

@[noinline] def prepare (U : Cells) (ps : List Vane.Pane) : Pair :=
  let d := Current.common (Current.numbers U ps)
  let M := Current.grid d U
  let xs := ps.map (Current.slice d)
  ⟨choose d M xs true,choose d M xs false⟩

@[noinline] def front (x : Wind) (ts : List Sky.Tile) :=
  let F := Outline.family x.desk.nodes
  prepare x.raw (ts.flatMap (Sky.loss F x.desk.frame))

open Cloud

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let bs := Sky.board d.frame ts
  let U := (Foam.board s d.nodes x.raw d.kernel).read
  let p := (front x bs).funded (contract U a)
  let rs := Inlet.rows s d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Bounds.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Port
end N18.Radial.TinyNative.Delta
