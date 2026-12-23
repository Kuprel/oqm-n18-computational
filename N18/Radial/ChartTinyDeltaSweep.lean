import N18.Radial.ChartTinyDeltaSail

namespace N18.Radial.TinyNative.Delta

namespace Sweep
open Rank

def fence (gs : List Control) : Control :=
  match gs with
  | [] => ⟨0,0⟩
  | g::rs => rs.foldl (fun p c => ⟨min p.a c.a,max p.b c.b⟩) g

structure Cluster where
  box : Control
  body : List Control

def size := 48

def groups : Nat → List Control → List Cluster
  | 0, _ => []
  | _+1, [] => []
  | n+1, g::gs =>
    let u := (g::gs).take size
    ⟨fence u,u⟩ :: groups n ((g::gs).drop size)

def seed (l h v : Int) : List Cluster → Int → Int
  | [],r => r
  | t::ts,r =>
    match t.body with
    | [] => seed l h v ts r
    | c::_ => seed l h v ts (max r (Rank.bound l h c.a (c.b*v)))

def consume (l h v : Int) : List Cluster → Int → Int
  | [],r => r
  | t::ts,r =>
    let x := Rank.bound l h t.box.a (t.box.b*v)
    let y := if 0 ≤ x && x ≤ r then r else Rank.maximum l h v t.body r
    if 0 ≤ y then consume l h v ts y else -1

structure Series where
  controls : List Control
  schedule : List Cluster

def prepare (cs : List Control) : Series := ⟨cs,groups cs.length cs⟩

def amount (l h v : Int) (cs : Series) (r : Int) : Int :=
  if 0 ≤ r ∧ 0 ≤ v ∧ (0 < h → l ≤ h) then consume l h v cs.schedule (seed l h v cs.schedule r)
  else Rank.maximum l h v cs.controls r

end Sweep
end N18.Radial.TinyNative.Delta
