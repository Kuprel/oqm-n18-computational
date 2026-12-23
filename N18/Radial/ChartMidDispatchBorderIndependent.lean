import N18.Radial.ChartMidDispatchBorderVertices

namespace N18.Radial.Fast.Refine.Latitude.Border

@[noinline] def individual (q : Sheet 1) (R : Reserve) (M : Market)
    (fuel : Nat) (A : Streaming.Bin) :=
  let P := Barter.prepare M
  let t := Skip.ticket (Tandem.offer P R M) 1 4 fuel A
  Streaming.settle P q A.bottom.view R M t

def coupled (q : Sheet 1) (R : Reserve) (M N : Market) (fuel : Nat) (A : PairBin) :=
  individual q R M fuel A.1 && individual q R N fuel A.2

end N18.Radial.Fast.Refine.Latitude.Border
