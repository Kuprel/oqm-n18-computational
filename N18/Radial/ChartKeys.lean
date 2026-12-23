import N18.Radial.ChartTests

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open Phase N18.Interpolation.LabelLaw.Ball.Offers

structure Key where
  straight : Bool
  positive : Bool
  l : ℚ
  m : ℚ
  r : ℚ
  deriving DecidableEq

def Key.node (a : Key) : Node := ⟨a.l,a.m,a.r⟩

def Key.read (a : Key) (X : Slices) := X a.straight a.positive a.node

def Key.of (s b : Bool) (q : Node) : Key := ⟨s,b,q.l,q.m,q.r⟩

def left (q : Patch) := Key.of true true q.u
def right (q : Patch) := Key.of q.straight q.positive q.v

def catalogue : Fin 22 → Key :=
  ![⟨true,true,0,0,51/1000⟩, ⟨true,true,0,51/1000,19/200⟩,
    ⟨true,true,51/1000,19/200,31/200⟩, ⟨true,true,19/200,31/200,23/100⟩,
    ⟨true,true,31/200,23/100,7/20⟩, ⟨true,true,23/100,7/20,11/20⟩,
    ⟨true,true,7/20,11/20,81/100⟩, ⟨true,true,11/20,81/100,1⟩,
    ⟨true,true,81/100,1,1⟩, ⟨true,false,0,0,1/6⟩, ⟨true,false,0,1/6,1/3⟩,
    ⟨true,false,1/6,1/3,1/2⟩, ⟨true,false,1/3,1/2,2/3⟩,
    ⟨true,false,1/2,2/3,5/6⟩, ⟨true,false,2/3,5/6,1⟩, ⟨true,false,5/6,1,1⟩,
    ⟨false,true,0,0,1/2⟩, ⟨false,true,0,1/2,1⟩, ⟨false,true,1/2,1,1⟩,
    ⟨false,false,0,0,1/2⟩, ⟨false,false,0,1/2,1⟩, ⟨false,false,1/2,1,1⟩]

def index (k : Key) := ((List.finRange 22).find? fun i => decide (catalogue i = k)).getD 0

def matchPair (q : Patch) : Bool :=
  decide (catalogue (index (left q)) = left q ∧ catalogue (index (right q)) = right q)

theorem indices {q : Patch} (h : matchPair q = true) :
    catalogue (index (left q)) = left q ∧ catalogue (index (right q)) = right q :=
  of_decide_eq_true h

abbrev Axis := Fin 22 × Slot

def components (X : Slices) (i : Axis) := (catalogue i.1).read X i.2

theorem read_left {q : Patch} (h : matchPair q = true) (X : Slices) (i : Slot) :
    components X (index (left q),i) = X true true q.u i := by
  simp only [components,(indices h).1]
  rfl

theorem read_right {q : Patch} (h : matchPair q = true) (X : Slices) (i : Slot) :
    components X (index (right q),i) = X q.straight q.positive q.v i := by
  simp only [components,(indices h).2]
  rfl

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
