import N18.Radial.ChartFastSweep

namespace N18.Radial.Fast


abbrev Slot := Bool × Fin 3
abbrev Axis := Fin 22 × Slot

def fold6 (f : Slot → Int) : Int :=
  (f (true,0) + (f (true,1) + f (true,2))) +
  (f (false,0) + (f (false,1) + f (false,2)))

def order : List Slot := [(true,0),(true,1),(true,2),(false,0),(false,1),(false,2)]

def prodUp (x y : Int) := up (x*y) Word.unit

def slotNumber (s : Slot) := (if s.1 then 0 else 3) + s.2.val
def number (a : Axis) := a.1.val*6 + slotNumber a.2
def index {n : Nat} (k : Fin n) (a : Axis) := k.val*132+number a

structure Sheet (n : Nat) where
  data : Array Int
  size : data.size = n*132

structure Piece (n : Nat) where
  lo : Fin n
  hi : Fin n
  amount : Int

structure Weights where
  first : Fin 22
  second : Fin 22
  low : Slot → Int
  high : Slot → Int
  weight : Int
  nominal : Word

namespace Sheet
variable {n : Nat} (B : Sheet n) (k : Fin n) (a : Axis)

def zero (n : Nat) : Sheet n := ⟨Array.replicate (n*132) 0,by simp⟩

theorem in_range : index k a < B.data.size := by
  rw [B.size,index,number,slotNumber]
  split <;> omega

@[inline] def atKey := B.data[index k a]'(B.in_range k a)

@[inline] def insert (x : Int) : Sheet n :=
  ⟨B.data.modify (index k a) (· + x),by rw [Array.size_modify,B.size]⟩

def scatter (i : Fin 22) (f : Slot → Int) (ts : List Slot) :=
  ts.foldl (fun q t => q.insert k (i,t) (f t)) B

def deposit (A : Weights) (m : Int) :=
  if m = 0 then B else
    let C := B.scatter k A.first (fun s => prodUp m (A.low s)) order
    C.scatter k A.second (fun s => prodUp m (A.high s)) order

def update (A : Weights) (s : Piece n) :=
  (B.deposit s.lo A s.amount).deposit s.hi A (A.weight-s.amount)

end Sheet

def Weights.dot (a : Weights) (v : Axis → Int) :=
  up (fold6 (fun i => a.low i*v (a.first,i)) + fold6 (fun i => a.high i*v (a.second,i))) Word.unit

def Weights.price {n : Nat} (a : Weights) (v : Sheet n) (k : Fin n) := a.dot (v.atKey k)

def Weights.numerator {n : Nat} (a : Weights) (s : Piece n) (v : Sheet n) :=
  a.price v s.lo*s.amount + a.price v s.hi*(a.weight-s.amount)

end N18.Radial.Fast
