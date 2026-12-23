import N18.Radial.ChartTinyFocusCapture

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

/-- A panel after geometry precomputation. Prices can now vary without
re-evaluating the projection or either slope table. -/
structure Panel where
  pane : Vane.Pane
  u : Rat
  angle : Rat
  cost : Charge

def panel (D : Key → Node) (g : Base) (r : Rates) (B : Cell) (n : Nat) : Panel :=
  let P := B.point g
  ⟨pane D B P,B.p.u,1/2^n,charge B g r P⟩

def draw (D : Key → Node) (g : Base) (r : Rates) (B : Cell)
    (n : Nat) (width : Rat) : Option Panel :=
  if B.possible g (B.point g) width then some (panel D g r B n) else none

namespace Panel
def quote (A : Panel) (p : Axis → Rat) := bill p A.pane
def length (A : Panel) (p : Axis → Rat) := A.cost.mass A.u (A.quote p)
def mass (A : Panel) (p : Axis → Rat) := A.angle * A.length p
def amount (A : Panel) (p : Axis → Rat) (i : Axis) := height A.pane i * A.mass p

end Panel

def total (ts : List Panel) (p : Axis → Rat) (i : Axis) :=
  (ts.map fun A => A.amount p i).sum

end N18.Radial.TinyNative.Delta.Shifted
