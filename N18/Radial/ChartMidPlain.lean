import N18.Radial.ChartMidDepot

namespace N18.Radial.Fast.Refine.Latitude.Plain

open Porch (Saved Panel save)

def raw (q : @& Panel) : Quad :=
  ⟨⟨q.t.t.point,q.t.f.point⟩,⟨q.f.t.point,q.f.f.point⟩⟩

def middle (x y : Saved) : Saved :=
  if h : x.a.valid = true ∧ y.a.valid = true ∧ x.b.valid = true ∧ y.b.valid = true then
    let l := Timber.average x.a y.a
    let u := Timber.average x.b y.b
    let w := { x.point.data with low := Timber.unpack l, high := Timber.unpack u }
    let signed := Two.mk ((x.point.signed.t + y.point.signed.t)/2) ((x.point.signed.f + y.point.signed.f)/2)
    let p := Spot.mk w signed (Spot.mean x.point.fee y.point.fee)
    ⟨p,l,u,
      (Timber.roundtrip (Timber.bounded_avg (Timber.bounded_row x.ha h.1) (Timber.bounded_row y.ha h.2.1)) rfl).symm,
      (Timber.roundtrip (Timber.bounded_avg (Timber.bounded_row x.hb h.2.2.1) (Timber.bounded_row y.hb h.2.2.2)) rfl).symm⟩
  else save (Porch.midpoint x.point y.point)

def line (q : @& Panel) (a : Bool) : Two Saved :=
  if a then ⟨middle q.f.t q.t.t,middle q.f.f q.t.f⟩
  else ⟨middle q.t.f q.t.t,middle q.f.f q.f.t⟩

def branch (q : @& Panel) (m : Two Saved) (a b : Bool) : Panel :=
  if a then if b then ⟨q.t,m⟩ else ⟨m,q.f⟩
  else if b then ⟨⟨q.t.t,m.t⟩,⟨q.f.t,m.f⟩⟩
       else ⟨⟨m.t,q.t.f⟩,⟨m.f,q.f.f⟩⟩

def kept (q : @& Quad) : Two Bool := ⟨q.keep true,q.keep false⟩

variable {r : Fin 13 → Nat} {c : Nat}

def row (T : Depot.Roots r c) (X : Signed (fun i => r i+1) (c+1)) (i : Fin 13) :=
  let p := T.get i
  let d := X.get i
  cache fun j => cache fun k =>
    let w := (p.get j).get k
    let f := (d.get j).get k
    let a := Two.mk (Depot.assign w.t.t f.t.t) (Depot.assign w.t.f f.t.f)
    let b := Two.mk (Depot.assign w.f.t f.f.t) (Depot.assign w.f.f f.f.f)
    Two.mk a b

def square (i : Fin 13) {n : Nat} (A : Cache (n+1) (Cache (c+1) Panel))
    (j : Fin n) (k : Fin c) (g : Pair) : Panel :=
  let u := A.get (endpoint j true)
  let v := A.get (endpoint j false)
  let a := Two.mk (at4 (u.get (endpoint k true)) g) (at4 (u.get (endpoint k false)) g)
  let b := Two.mk (at4 (v.get (endpoint k true)) g) (at4 (v.get (endpoint k false)) g)
  if i.val = 0 ∧ j.val = 0 ∧ g = (true,true) then
    ⟨a,⟨save (Basal.reset b.t.point),save (Basal.reset b.f.point)⟩⟩
  else ⟨a,b⟩

end N18.Radial.Fast.Refine.Latitude.Plain
