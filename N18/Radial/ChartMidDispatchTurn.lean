import N18.Radial.ChartMidDispatchTandem

namespace N18.Radial.Fast.Refine.Turn

variable {r : Fin 13 → Nat} {k : Nat}

@[inline] def segment (j m : Nat) (x y : Int) :=
  let n := if x ≤ y then j else j+1
  if n = 0 ∧ 0 < m then x else
  if n = m ∧ 0 < m then y else
  ((m : Int)*x + n*(y-x)) / m

@[inline] def floorAt (j m : Nat) (f : Pair → Int) :=
  min (segment j m (f (false,false)) (f (false,true)))
    (segment j m (f (true,false)) (f (true,true)))

@[noinline] def merge (piece den : Nat) (X : Four (Signed r k)) : Signed r k :=
  keep fun i =>
    let Y := save4 fun e => (at4 X e).get i
    cache fun j =>
      let Z := save4 fun e => (at4 Y e).get j
      cache fun l =>
        let A := save4 fun e => (at4 Z e).get l
        save4 fun g => save2 fun a =>
          floorAt piece den fun e => (at4 (at4 A e) g).get a

def combine (piece den : Nat) (x y : Two (Signed r k)) :=
  merge piece den (save4 fun e => (if e.2 then y else x).get e.1)

end N18.Radial.Fast.Refine.Turn
