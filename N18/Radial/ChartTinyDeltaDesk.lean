import N18.Radial.ChartTinyDeltaPower

namespace N18.Radial.TinyNative.Delta


structure Desk where
  nodes : Key → Node
  kernel : Cells
  t : Vec
  c : Vec
  frame : Base
  rates : Rates
  lanes : List Corridor

/-- The lookup tables are built once per parameter box. -/
@[noinline] def assemble (D : Key → Node) (bot top : List Entry)
    (l u : Rat) (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) : Desk :=
  let d := stash D
  let m := Cap.board d.val bot top l u
  ⟨d.val,m.read,(stash t).val,(stash c).val,g,r,gs⟩

namespace Desk

def allowed (x : Desk) := Cap.allowed x.nodes x.kernel

@[noinline] def paid (x : Desk) :=
  let dropped := losses x.nodes x.frame x.lanes
  contract x.kernel (totals dropped)

@[noinline] def build (x : Desk) (p : Values) :=
  retained x.nodes x.rates x.frame p x.lanes

@[noinline] def keep (x : Desk) (n : Nat) (bs : List Block) :=
  retreat x.t x.kernel n (seed x.c) bs

def valid (x : Desk) (n m : Nat) (z : Values) :=
  let p := x.paid
  let bs := x.build p
  x.allowed && checkCharge p && checkBlocks bs && optimize x.kernel (x.keep n bs) m z

end Desk

end N18.Radial.TinyNative.Delta
