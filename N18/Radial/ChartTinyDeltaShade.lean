import N18.Radial.ChartTinyDeltaLee

namespace N18.Radial.TinyNative.Delta


namespace Shade
open Directed Quick

def flat : Factor := ⟨false,0,0⟩

def sheet (D : Key → Node) (g : Base) (b : BandData) (l u : Rat) :=
  let P := Glint.sheet D g b l u
  let m := amounts flat b.a g.ik (u-l)
  Vane.Pane.mk { P.e with mass := Vector.ofFn fun j => min (P.e.mass.get j) (m.get j) } P.y

def loss (D : Key → Node) (g : Base) (b : BandData) (l u : Rat) :=
  let f := firstY g b l u
  if l < f then [sheet D g b l f] else []

def panels (D : Key → Node) (g : Base) (ts : List Parcel) :=
  ts.flatMap fun y => loss D g y.b y.l y.u

def slow (U : Cells) (ps : List Vane.Pane) (b : Bool) : Values :=
  create fun i => if 1 ≤ i.1.val ∧ i.1.val ≤ 8 then
    Directed.quote U (i.1,b,i.2.2) ps else 0

def choose (d : Nat) (M : Current.Grid) (ps : List Current.Slice) (b : Bool) : Values :=
  create fun i => if 1 ≤ i.1.val ∧ i.1.val ≤ 8 then
    Current.quote d (M.get (i.1,b,i.2.2)) ps else 0

def prepared (U : Cells) (ps : List Vane.Pane) : Pair :=
  ⟨slow U ps true,slow U ps false⟩

@[noinline] def prepare (U : Cells) (ps : List Vane.Pane) : Pair :=
  let d := Current.common (Current.numbers U ps)
  let M := Current.grid d U
  let xs := ps.map (Current.slice d)
  ⟨choose d M xs true,choose d M xs false⟩

@[noinline] def prepay (x : Wind) (ts : List Parcel) :=
  prepare x.raw (panels x.desk.nodes x.desk.frame ts)

def check (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let U := (Lee.board x.raw d.kernel).read
  let p := (prepay x ts).funded (contract U a)
  let vs := Lumen.stock d p ts
  let y := Upfront.late (contract U a)
  let zs := Incremental.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    Lee.tested d ts p zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Shade
end N18.Radial.TinyNative.Delta
