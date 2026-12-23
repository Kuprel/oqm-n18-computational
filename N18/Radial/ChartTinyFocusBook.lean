import N18.Radial.ChartTinyFocusMoments
import N18.Radial.ChartTinyDeltaSurf

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

/-- Data that remain fixed for all panels along an oriented meridian. -/
structure Track where
  k : Kind
  b : Bool
  pos : Bool
  e : Bool
  a : Bool
  width : Rat
  spans : List Fence

def prepare (D : Key → Node) (g : Base) (r : Rates) (B : Cell) (n : Nat) : MeanPanel :=
  let P := B.point g
  ⟨panel D g r B n, moments P B.p.b.a Word.one (B.p.u-B.p.l)⟩

def drawMean (D : Key → Node) (g : Base) (r : Rates) (B : Cell)
    (n : Nat) (width : Rat) : Option MeanPanel :=
  let P := B.point g
  if B.possible g P width then
    let A : Panel := ⟨pane D B P,B.p.u,1/2^n,charge B g r P⟩
    some ⟨A,moments P B.p.b.a Word.one (B.p.u-B.p.l)⟩
  else none

def sectionAt (D : Key → Node) (g : Base) (r : Rates) (T : Track) (F : Fence) (a : Arc) :=
  let B : Cell := ⟨⟨⟨T.k,T.b,T.pos,a⟩,F.l,F.u⟩,T.e,T.a⟩
  drawMean D g r B F.n T.width

@[noinline] def book (D : Key → Node) (g : Base) (r : Rates) (ts : List Track) :=
  ts.flatMap fun T => T.spans.flatMap fun F =>
    (Surf.ring F.n).filterMap (sectionAt D g r T F)

def billTotal (ts : List MeanPanel) (p : Axis → Rat) (i : Axis) :=
  (ts.map fun A => improved A p i).sum

end N18.Radial.TinyNative.Delta.Shifted
