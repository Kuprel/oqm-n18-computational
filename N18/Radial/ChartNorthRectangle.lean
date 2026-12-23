import N18.Radial.ChartFirstSample
import N18.Radial.ChartNorthRun

namespace N18.Radial.Fast.Refine

namespace Rectangle
variable {r : Fin 13 → Nat} {c : Nat}

def floorAt (f : Pair → Int) :=
  min (min (f (false,false)) (f (false,true))) (min (f (true,false)) (f (true,true)))

def merge (X : Four (Signed r c)) : Signed r c :=
  keep fun i =>
    let Y := save4 fun e => (at4 X e).get i
    cache fun j =>
      let Z := save4 fun e => (at4 Y e).get j
      cache fun k =>
        let A := save4 fun e => (at4 Z e).get k
        save4 fun g => save2 fun a =>
          floorAt fun e => (at4 (at4 A e) g).get a

def lower (D : Board r c) (I : Input) (J : Edges.Store)
    (C T : Bool → Word) : Signed r c :=
  merge (save4 fun e => signedData noLoss D I (C e.1) (T e.2) J)

end Rectangle
end N18.Radial.Fast.Refine
