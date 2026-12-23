import N18.Radial.ChartTinyDeltaJet

namespace N18.Radial.TinyNative.Delta

namespace Shore
open Directed Quick

def tap (r : Rat) := min 1 (5/8+r/2)

def den (r : Rat) := 2*tap r*(r+tap r)^2

def origin (r : Rat) := r*(r+2*tap r)*tap r^2/den r

def middle (r : Rat) := origin r+(r^2+2*r*tap r+3*tap r^2)/(2*den r)

def edge (r : Rat) := 1-(1-r)*(1-tap r)^2*(1+r+2*tap r)/den r

def safe (r : Rat) := 0 < tap r ∧ 0 ≤ origin r ∧ 0 ≤ middle r ∧ 0 ≤ edge r

instance (r : Rat) : Decidable (safe r) := by unfold safe; infer_instance

def basis (r : Rat) (j : Fin 3) :=
  if j.val = 0 then origin r else if j.val = 1 then middle r else edge r

def weight (r : Rat) (j : Fin 3) :=
  if safe r then min 1 (basis r j) else Foam.weight r j

def degree (s : Rat) (D : Key → Node) (i : Axis) :=
  weight (Foam.amount s (D i.1).l) i.2.2

def value (U : Cells) (i j : Axis) (p : Rat) :=
  let k := (i.1,true,i.2.2)
  let a := U k (j.1,true,j.2.2)
  let b := U k (j.1,false,j.2.2)
  max a (((1+p)*a+(1-p)*b)/2)

@[noinline] def board (s : Rat) (D : Key → Node) (U W : Cells) :=
  let A := tabulate (degree s D)
  tabulate fun i => tabulate fun j =>
    if Foam.joined i.1 j.1 then value U i j (A.get i * A.get j) else W i j

open Cloud

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let bs := Sky.board d.frame ts
  let U := (board s d.nodes x.raw d.kernel).read
  let p := (Port.front x bs).funded (contract U a)
  let rs := Jet.rows s d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Bounds.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Shore

end N18.Radial.TinyNative.Delta
