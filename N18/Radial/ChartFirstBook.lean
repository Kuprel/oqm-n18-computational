import N18.Radial.ChartFastShelf

namespace N18.Radial.Fast.Refine


/-- A charge is evaluated when the final price sheet becomes available. -/
structure Charge (n : Nat) where
  weights : Weights
  piece : Piece n
  available : Int

structure Book (n : Nat) where
  table : Sheet n
  entries : List (Charge n)

namespace Book
variable {n : Nat}

def empty (n : Nat) : Book n := ⟨Sheet.zero n,[]⟩

def cost (V : Sheet n) (a : Charge n) :=
  max 0 (a.weights.numerator a.piece V - a.available)

def due (B : Book n) (V : Sheet n) :=
  B.entries.foldl (fun z a => z + cost V a) 0

def push (B : Book n) (w : Weights) (s : Piece n) (m : Int) : Book n :=
  ⟨B.table.update w s,⟨w,s,m*w.weight⟩::B.entries⟩

def add (B : Book (n+1)) (P : Sheet (n+1)) (w : Weights) (m : Int) :=
  B.push w (choose (w.price P) m w.weight) m

end Book

end N18.Radial.Fast.Refine
