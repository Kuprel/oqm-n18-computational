import N18.Radial.ChartMidDispatchTurn

namespace N18.Radial.Fast.Refine.Turn

variable {r : Fin 13 → Nat} {c : Nat}

/-- Each row of bias chords is reused on the two adjoining tilt intervals. -/
@[noinline] def chord (piece den : Nat) (x y : Signed r c) : Signed r c :=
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
          Two.mk (segment piece den a.t b.t) (segment piece den a.f b.f)

def segmentC (j n k m : Nat) (x y : Two (Signed r c)) :=
  chord k m (chord j n x.f x.t) (chord j n y.f y.t)

def start (a b j n : Nat) := a + ((b-a)*j)/n
def finish (a b j n : Nat) := a + ((b-a)*(j+1) + (n-1))/n

end N18.Radial.Fast.Refine.Turn
