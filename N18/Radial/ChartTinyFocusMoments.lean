import N18.Radial.ChartTinyFocusStrip

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

def radial (P : Vane.Pane) (i : Axis) :=
  max 0 (Envelope.height P.e.caps i.1 * side P.y i.2.1)

/-- Full-cell angular means of the unsigned quadratic factors. The
signed longitude multiplier is majorized separately. -/
def moments (P : Position) (A : Arc) (w : Word) (L : Rat) :=
  amounts (ratios P.f P.z) A w L

def mean (P : Vane.Pane) (a : Row Rat) (i : Axis) :=
  radial P i * a.get i.2.2

structure MeanPanel extends Panel where
  full : Row Rat

def improved (A : MeanPanel) (p : Axis → Rat) (i : Axis) :=
  min (A.amount p i) (mean A.pane A.full i)

end N18.Radial.TinyNative.Delta.Shifted
