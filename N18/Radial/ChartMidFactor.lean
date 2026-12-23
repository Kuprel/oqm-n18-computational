import N18.Radial.ChartMidAggregate

namespace N18.Radial.MidCalc
open N18.Radial.Fast


open N18.Interpolation.Shells.Moment MidCalc.Aggregate

structure Factor (k m : Nat) where
  U : Mat 88 k
  D : Mat 88 m
  b : Cache 88 Int
  l : Cache 88 Int
  p : Int
  bound : Int

structure Geometry where
  K : Mat 88 88
  G : Mat 88 88
  z : Cache 88 Int
  q : Cache 88 Int

namespace Factor

variable {k m : Nat} (F : Factor k m) (g : Geometry)

def mismatch (i j : Fin 88) : Int :=
  let u := sumI fun h => Mat.read F.U i h*Mat.read F.U j h
  let d := sumI fun h => Mat.read F.D i h*Mat.read F.D j h
  (Mat.read g.K i j*(priceUnit^2/unit)+d-u)*qden -
    (g.q.get i*F.l.get j+g.q.get j*F.l.get i)*priceUnit

def okay : Bool := decide (
    (sumI fun i => mag (F.b.get i)) ≤ 16*priceUnit ∧
    ∀ i j, mag (F.mismatch g i j)*100000000000 ≤ priceUnit^2*qden)

def rowValues : Cache k Int :=
  let v := Mat.save (fun i h => sumI fun j => Mat.read g.G i j*Mat.read F.U j h)
  cache fun a => sumI fun h => mag (sumI fun i => Mat.read F.U i a*Mat.read v i h)

def diffSq : Int :=
  let c := cache (fun i => g.z.get i*priceUnit - 2*zden*F.b.get i)
  sumI fun a => (sumI fun i => Mat.read F.U i a*c.get i)^2

def maximum (x : Cache k Int) :=
  Fin.foldl k (fun a i => max a (x.get i)) 0

def radScale := (2*zden*priceUnit^2)^2

def enough (rows : Cache k Int) (h : Int) :=
  let t := maximum rows
  let l := t * 4000 * priceUnit^2
  let r := (F.bound * (2*zden*priceUnit))^2
  decide (0 ≤ t ∧ 0 ≤ F.bound ∧ (∀ i, rows.get i ≤ t) ∧
    h + l ≤ r ∧ 4*h*l ≤ (r-h-l)^2)

def radius : Bool := F.enough (F.rowValues g) (F.diffSq g)

end Factor

end N18.Radial.MidCalc
