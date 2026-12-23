import N18.Radial.ChartLatitudeJoint

namespace N18.Radial.Fast.Refine.Latitude.Desk

open Express

variable {n : Nat}

@[inline] def put (P : Sheet n) (k : Fin n) (j : Fin 22) (b : Fin 6) (x : Int) : Sheet n :=
  let i := k.val*132+(j.val*6+b.val)
  have h : i < P.data.size := by rw [P.size]; unfold i; omega
  ⟨P.data.set i (P.data[i] + x),by rw [Array.size_set,P.size]⟩

@[inline] def bump (P : Sheet n) (k : Fin n) (j : Fin 22) (b : Fin 6) (m x : UInt64) :=
  if x == 0 then P else put P k j b (Posting.product m x)

def scatter (P : Sheet n) (k : Fin n) (j : Fin 22) (v : @& PriceRows.Block) (m : UInt64) :=
  let a := bump P k j 0 m v.a
  let b := bump a k j 1 m v.b
  let c := bump b k j 2 m v.c
  let d := bump c k j 3 m v.d
  let e := bump d k j 4 m v.e
  bump e k j 5 m v.f

def packed (w : @& Weights) (a b : @& PriceRows.Block) :=
  a.valid && b.valid && PackedCost.fits w.weight

def deposit (P : Sheet n) (k : Fin n) (w : @& Weights) (a b : @& PriceRows.Block) :=
  if w.weight = 0 then P else
  if packed w a b then
    let m := Limb.word w.weight
    let Q := scatter P k w.first a m
    scatter Q k w.second b m
  else Dense.deposit P k w w.weight

def enter (D : Assets) (e : @& Asset) :=
  let m := deposit D.mass 0 e.w e.a e.b
  let a := if e.m = 0 then D.active else D.active.push ⟨e.w,e.a,e.b,e.m⟩
  Assets.mk m a

def issue (v : PriceRows.Table (n+1)) (S : Summary (n+1)) (e : Asset) :=
  let k := Posting.tier v e.w e.a e.b e.m
  Summary.mk (deposit S.cash k e.w e.a e.b) (⟨e,k⟩::S.allocations)

def move (V : PriceRows.Table 1) (s : Sheet 1 × Solve.Active) (e : Solve.Bidder) :=
  if PriceRows.quote V e.w e.a e.b 0 ≤ e.m then
    (deposit s.1 0 e.w e.a e.b,s.2)
  else (s.1,s.2.push e)

end N18.Radial.Fast.Refine.Latitude.Desk
