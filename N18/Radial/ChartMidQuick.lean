import N18.Radial.ChartMidTriangle

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Quick

def seed (n : Nat) :=
  let s := n.log2 / 2 - 29
  (Nat.sqrt (n >>> (s+s)) + 1) <<< s

@[inline] def step (n x : Nat) := (x+n/x) >>> 1

def root (n : Nat) :=
  let a := seed n
  let r := step n (step n a)
  if r*r ≤ n ∧ n < (r+1)*(r+1) then r else Nat.sqrt n

@[inline] def width (x : Int) := Int.ofNat (root x.toNat) + 1

def point (A : Affine) (v : Cache 8 Int) : Pool.Point :=
  let x0 := v.get 0
  let x1 := v.get 1
  let x2 := v.get 2
  let x3 := v.get 3
  let x4 := v.get 4
  let x5 := v.get 5
  let x6 := v.get 6
  let x7 := v.get 7
  let m := A.center.get 0 * x0 +
    A.center.get 1 * x1 +
    A.center.get 2 * x2 +
    A.center.get 3 * x3 +
    A.center.get 4 * x4 +
    A.center.get 5 * x5 +
    A.center.get 6 * x6 +
    A.center.get 7 * x7
  let q := x0 * (A.dot 0 0 * x0) +
    x1 * (A.dot 1 0 * x0 + A.dot 1 1 * x1) +
    x2 * (A.dot 2 0 * x0 + A.dot 2 1 * x1 + A.dot 2 2 * x2) +
    x3 * (A.dot 3 0 * x0 + A.dot 3 1 * x1 + A.dot 3 2 * x2 + A.dot 3 3 * x3) +
    x4 * (A.dot 4 0 * x0 + A.dot 4 1 * x1 + A.dot 4 2 * x2 + A.dot 4 3 * x3 + A.dot 4 4 * x4) +
    x5 * (A.dot 5 0 * x0 + A.dot 5 1 * x1 + A.dot 5 2 * x2 + A.dot 5 3 * x3 + A.dot 5 4 * x4 + A.dot 5 5 * x5) +
    x6 * (A.dot 6 0 * x0 + A.dot 6 1 * x1 + A.dot 6 2 * x2 + A.dot 6 3 * x3 + A.dot 6 4 * x4 + A.dot 6 5 * x5 + A.dot 6 6 * x6) +
    x7 * (A.dot 7 0 * x0 + A.dot 7 1 * x1 + A.dot 7 2 * x2 + A.dot 7 3 * x3 + A.dot 7 4 * x4 + A.dot 7 5 * x5 + A.dot 7 6 * x6 + A.dot 7 7 * x7)
  ⟨m,width q⟩

variable {r c : Nat}

def sweep (A : Affine) (V : Pool.Nets r c (Cache 8 Int)) : Pool.Nets r c Pool.Point :=
  let B := Fuel.lower A
  cache fun i => cache fun j => point B ((V.get i).get j)

def charge (P : Pool.Group r c) (V : Pool.Nets r c (Cache 8 Int))
    (T : Terms) (m : Fin r → Fin c → Int) (e : Cache 9 (Fin 89)) :=
  let a := sweep T.rows V
  let h := Pool.accumulate fun j => Fuel.sweep a j (P.get j) T (m j)
  Ledger.scatter e.get h

end Quick

end N18.Radial.MidCalc
