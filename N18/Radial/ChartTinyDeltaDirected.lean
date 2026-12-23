import N18.Radial.ChartTinyDeltaVane

namespace N18.Radial.TinyNative.Delta


namespace Directed

def fee (U : Cells) (i : Axis) (P : Vane.Pane) (j : Fin 3) :=
  2 * max 0 (Vane.level U i P j) * P.e.mass.get j

def part (U : Cells) (i : Axis) (P : Vane.Pane) :=
  ((List.finRange 3).map (fee U i P)).sum

def quote (U : Cells) (i : Axis) (ps : List Vane.Pane) := (ps.map (part U i)).sum

structure Pair where
  pos : Values
  neg : Values

def choose (U : Cells) (v : Values) (ps : List Vane.Pane) (b : Bool) : Values :=
  create fun i => if 1 ≤ i.1.val ∧ i.1.val ≤ 4 then
    quote U (i.1,b,i.2.2) ps else entry v i

def prepare (U : Cells) (v : Values) (ps : List Vane.Pane) : Pair :=
  ⟨choose U v ps true,choose U v ps false⟩

def Pair.active (p : Pair) (a : Values) := Pair.mk (Split.early p.pos a) (Split.early p.neg a)

def Pair.rate (p : Pair) (y : Fast.Word) : Values :=
  create fun i => Vane.roof y (entry p.pos i) (entry p.neg i)

def Pair.check (p : Pair) := checkCharge p.pos && checkCharge p.neg

end Directed

end N18.Radial.TinyNative.Delta
