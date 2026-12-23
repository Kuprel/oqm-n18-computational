import N18.Radial.ChartMidDispatchBorder

namespace N18.Radial.Fast.Refine.Turn

variable {r : Fin 13 → Nat} {c : Nat}

@[inline] def point (j m : Nat) (x y : Int) :=
  if j = 0 then x else if j = m then y else x + (j*(y-x))/m

@[noinline] def vertex (piece den : Nat) (x y : Signed r c) : Signed r c :=
  keep fun i =>
    let a := x.get i
    let b := y.get i
    cache fun j =>
      let a := a.get j
      let b := b.get j
      cache fun k =>
        let a := a.get k
        let b := b.get k
        save4 fun g =>
          let a := at4 a g
          let b := at4 b g
          Two.mk (point piece den a.t b.t) (point piece den a.f b.f)

end N18.Radial.Fast.Refine.Turn

namespace N18.Radial.Fast.Refine.Latitude.Border

@[noinline] def accept (q : Sheet 1) (R : Reserve) (M N : Market)
    (fuel : Nat) (A : PairBin) :=
  let P := Barter.prepare M
  let Q := Barter.prepare N
  let price := Tandem.dual (Tandem.offer P R M) (Tandem.offer Q R N)
  let paid := fun (B : Streaming.Bin) =>
    let t := Skip.ticket price 1 4 fuel B
    Streaming.settle P q B.bottom.view R M t &&
      Streaming.settle Q q B.bottom.view R N t
  paid A.1 && paid A.2

end N18.Radial.Fast.Refine.Latitude.Border
