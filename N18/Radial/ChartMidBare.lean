import N18.Radial.ChartMidQuick

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Bare

variable {r c : Nat}


def absorb (A : Ledger 9) (G : Matrix9) (eps norm area d a : Int) (f : Bool) :=
  if a = 0 ∧ f = false then A else
    let n := norm + priceUnit
    let b := Ledger.lin area d a f
    let t := a*d*d
    let k := a
    let q := b
    let c := t * (Ledger.one G 1+Ledger.one G 5) +
      eps * (a*n*n + 2*mag b*n + 4*t)
    let M := if a = 0 then A.mat else
      cache fun i => cache fun j => A.K i j + k * get9 G i j
    Ledger.mk M (cache fun i => A.vec.get i + q*Ledger.one G i) (A.base+c)

def record (A : Ledger 9) (V : Pool.Nets r c Pool.Point) (i : Fin r) (j : Fin c)
    (p : Packet) (R : Terms) (m : Int) :=
  let f := decide (m < 0)
  let d := max 1 (mag m)
  let z := if f then p.data.high else -p.data.low
  let t := Pool.limit V i j f + up (100000*R.norm + p.drift*R.trend + z*priceUnit) unit
  absorb A p.data.matrix 144115189 R.norm p.area d (coeff p.area d t) f

def sweep (C : Pool.Nets r c Pool.Point) (i : Fin r) (P : Cache c Packet)
    (T : Terms) (m : Fin c → Int) :=
  Fin.foldl c (fun a j => record a C i j (P.get j) T (m j)) (Ledger.empty 9)


def restore (A : Ledger 9) : Ledger 9 :=
  ⟨cache (fun i => cache fun j => A.K i j * (priceUnit*priceUnit)),
   cache (fun i => A.vec.get i * priceUnit),A.base⟩

def charge (P : Pool.Group r c) (V : Pool.Nets r c (Cache 8 Int))
    (T : Terms) (m : Fin r → Fin c → Int) (e : Cache 9 (Fin 89)) :=
  let a := Quick.sweep T.rows V
  let h := Pool.accumulate fun j => restore (sweep a j (P.get j) T (m j))
  Ledger.scatter e.get h

end Bare

end N18.Radial.MidCalc
