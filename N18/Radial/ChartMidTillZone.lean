import N18.Radial.ChartMidTillNote

namespace N18.Radial.Fast.Refine.Latitude.Till

abbrev Panel := Four Corner

def scores (q : @& Panel) (s : Bool) : Scores :=
  if s then ⟨q.f.f.t,q.f.t.t,q.t.f.t,q.t.t.t⟩
  else ⟨q.f.f.f,q.f.t.f,q.t.f.f,q.t.t.f⟩

def cut (q : @& Panel) :=
  let level := if q.f.f.w.first.val < 16 then Word.unit/80 else Word.unit/1550
  (scores q false).cutting (scores q true) level false

def line (q : @& Panel) (a : Bool) : Two Corner :=
  if a then ⟨middle q.f.t q.t.t,middle q.f.f q.t.f⟩
  else ⟨middle q.t.f q.t.t,middle q.f.f q.f.t⟩

def branch (q : @& Panel) (m : Two Corner) (a b : Bool) : Panel :=
  if a then if b then ⟨q.t,m⟩ else ⟨m,q.f⟩
  else if b then ⟨⟨q.t.t,m.t⟩,⟨q.f.t,m.f⟩⟩
       else ⟨⟨m.t,q.t.f⟩,⟨m.f,q.f.f⟩⟩

variable {r : Fin 13 → Nat} {c : Nat}

def row (T : Depot.Roots r c) (X : Signed (fun i => r i+1) (c+1)) (i : Fin 13) :=
  let p := T.get i
  let d := X.get i
  cache fun j => cache fun k =>
    let w := (p.get j).get k
    let f := (d.get j).get k
    let a := Two.mk (put w.t.t f.t.t) (put w.t.f f.t.f)
    let b := Two.mk (put w.f.t f.f.t) (put w.f.f f.f.f)
    Two.mk a b

def square (i : Fin 13) {n : Nat} (A : Cache (n+1) (Cache (c+1) Panel))
    (j : Fin n) (k : Fin c) (g : Pair) : Panel :=
  let u := A.get (endpoint j true)
  let v := A.get (endpoint j false)
  let a := Two.mk (at4 (u.get (endpoint k true)) g) (at4 (u.get (endpoint k false)) g)
  let b := Two.mk (at4 (v.get (endpoint k true)) g) (at4 (v.get (endpoint k false)) g)
  if i.val = 0 ∧ j.val = 0 ∧ g = (true,true) then
    ⟨a,⟨lift (Porch.save (Basal.reset b.t.view.point)),lift (Porch.save (Basal.reset b.f.view.point))⟩⟩
  else ⟨a,b⟩

end N18.Radial.Fast.Refine.Latitude.Till
