import N18.Radial.ChartTinyDeltaShade

namespace N18.Radial.TinyNative.Delta

namespace Foam
open Quick Directed

def upperKey (k : Key) := 2 ≤ k.val ∧ k.val < 9
def lowerKey (k : Key) := 11 ≤ k.val ∧ k.val < 16

def joined (k l : Key) := decide ((2 ≤ k.val ∧ k.val < 9 ∧ 11 ≤ l.val ∧ l.val < 16) ∨
  (2 ≤ l.val ∧ l.val < 9 ∧ 11 ≤ k.val ∧ k.val < 16))

def amount (s z : Rat) := min (4/5) (max 0 s * max 0 (z-1/50))

def weight (r : Rat) (j : Fin 3) :=
  if j.val = 0 then (1 - 1/(1+r)^2)/2 else if j.val = 1 then 3/4 else 1

def degree (s : Rat) (D : Key → Node) (i : Axis) :=
  weight (amount s (D i.1).l) i.2.2

def special (s : Rat) (D : Key → Node) (U : Cells) (i j : Axis) :=
  let k := (i.1,true,i.2.2)
  let a := U k (j.1,true,j.2.2)
  let b := U k (j.1,false,j.2.2)
  let p := degree s D i * degree s D j
  max a (((1+p)*a+(1-p)*b)/2)

@[noinline] def board (s : Rat) (D : Key → Node) (U W : Cells) :=
  tabulate fun i => tabulate fun j =>
    if joined i.1 j.1 then special s D U i j else W i j

def cut (b : Bool) : Rat := if b then 51/1000 else 1/6

def fixed (s : Rat) (g : Base) (b : BandData) (l u : Rat) :=
  let P := sweepAt g b l u
  (!b.k.straight) || decide (rat P.z.b < cut b.b) ||
    decide (rat (Vane.longitude P).b ≤ -amount s (rat P.z.b))

def guard (s : Rat) (D : Key → Node) (r : Rates) (g : Base) (p : Pair) (v : Values) (y : Parcel) :=
  fixed s g y.b y.l y.u ||
    (sift (Lumen.retainAt D r g p y.b y.l y.u) v).isEmpty

@[noinline] def tested (s : Rat) (d : Desk) (ts : List Parcel) (p : Pair) (zs : List Clip) :=
  let v := Lee.cap d zs
  ts.all (guard s d.nodes d.rates d.frame p v)

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let U := (board s d.nodes x.raw d.kernel).read
  let p := (Shade.prepay x ts).funded (contract U a)
  let vs := Lumen.stock d p ts
  let y := Upfront.late (contract U a)
  let zs := Incremental.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested s d ts p zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Foam
end N18.Radial.TinyNative.Delta
