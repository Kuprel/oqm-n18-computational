import N18.Radial.ChartFirstBisect

namespace N18.Radial.Fast.Refine


abbrev Signed (r : Fin 13 → Nat) (c : Nat) :=
  Family fun i => Cache (r i) (Cache c (Four (Two Int)))

abbrev Cell (r : Fin 13 → Nat) (c : Nat) :=
  Pair × (Sigma fun i => Fin (r i)) × Fin c

@[inline] def endpoint {k : Nat} (i : Fin k) (s : Bool) : Fin (k+1) :=
  if s then i.succ else i.castSucc

variable {r : Fin 13 → Nat} {c n : Nat}

def walk (next : Book n → Cell r c → Book n) (start : Book n) :=
  Fin.foldl 13 (fun u i =>
    Fin.foldl (r i) (fun v j =>
      Fin.foldl c (fun w k =>
        allFour (fun z g => next z (g,⟨i,j⟩,k)) w) v) u) start

structure Test (r : Fin 13 → Nat) (c : Nat) where
  board : Board (fun i => r i+1) (c+1)
  signed : Signed (fun i => r i+1) (c+1)
  dy : Cache 13 Word
  gamma : Word
  extra : Bool
  depth : Nat

namespace Test
variable (Z : Test r c) (x : Cell r c)

def quad : Quad :=
  let p := Z.board.table.get x.2.1.1
  let d := Z.signed.get x.2.1.1
  save4 fun t =>
    let j := endpoint x.2.1.2 t.1
    let k := endpoint x.2.2 t.2
    let w := (at4 ((p.get j).sites.get k) x.1).w
    ⟨w,at4 ((d.get j).get k) x.1,(Z.gamma.prod w.nominal).b⟩

def spacing : Spacing :=
  let p := Z.board.table.get x.2.1.1
  let ends := save2 fun s =>
    let v := p.get (endpoint x.2.1.2 s)
    Ridge.mk v.z v.l
  ⟨Z.dy.get x.2.1.1,c,ends⟩

def step (P : Sheet (n+1)) (B : Book (n+1)) (v : Cell r c) :=
  Quad.process Z.extra P Z.depth (Z.spacing v) (Z.quad v) B

def collect (P : Sheet (n+1)) :=
  walk (Z.step P) (Book.empty (n+1))

end Test

end N18.Radial.Fast.Refine
