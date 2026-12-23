import N18.Radial.ChartTinyDeltaUpfront

namespace N18.Radial.TinyNative.Delta


namespace Lee
open Directed Quick

def upperKey (k : Key) := 3 ≤ k.val ∧ k.val < 9
def lowerKey (k : Key) := 11 ≤ k.val ∧ k.val < 16

def joined (k l : Key) := decide ((3 ≤ k.val ∧ k.val < 9 ∧ 11 ≤ l.val ∧ l.val < 16) ∨
  (3 ≤ l.val ∧ l.val < 9 ∧ 11 ≤ k.val ∧ k.val < 16))

def special (U : Cells) (i j : Axis) :=
  let k := (i.1,true,i.2.2)
  let a := U k (j.1,true,j.2.2)
  let b := U k (j.1,false,j.2.2)
  max a ((a+b)/2)

@[noinline] def board (U W : Cells) :=
  tabulate fun i => tabulate fun j =>
    if joined i.1 j.1 then special U i j else W i j

def cut (b : Bool) : Rat := if b then 19/200 else 1/6

def fixed (g : Base) (b : BandData) (l u : Rat) :=
  let P := sweepAt g b l u
  (!b.k.straight) || decide (rat P.z.b < cut b.b) || decide (rat (Vane.longitude P).b ≤ 0)

def guard (D : Key → Node) (r : Rates) (g : Base) (p : Pair) (v : Values) (y : Parcel) :=
  fixed g y.b y.l y.u ||
    (sift (Lumen.retainAt D r g p y.b y.l y.u) v).isEmpty

@[noinline] def cap (d : Desk) (zs : List Clip) :=
  cost d.t d.kernel (fastStock (seed d.c) zs)

@[noinline] def tested (d : Desk) (ts : List Parcel) (p : Pair) (zs : List Clip) :=
  let v := cap d zs
  ts.all (guard d.nodes d.rates d.frame p v)

def check (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let U := (board x.raw d.kernel).read
  let p := (Glint.prepay x ts).funded (contract U a)
  let vs := Lumen.stock d p ts
  let y := Upfront.late (contract U a)
  let zs := Incremental.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d ts p zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Lee
end N18.Radial.TinyNative.Delta
