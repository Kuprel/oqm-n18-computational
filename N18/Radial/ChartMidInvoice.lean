import N18.Radial.ChartMidPool

namespace N18.Radial.MidCalc
open N18.Radial.Fast


open N18.Interpolation.Shells.Moment

namespace Pool

def projected {k : Nat} (v : Cache 8 (Fin 88)) (dual : Bool) (B : Mat 88 (k+1)) :=
  Mat.board (fun i j => if dual then -Mat.read B (v.get i) j else Mat.read B (v.get i) j)

def controls (A : Affine) (p : Cache 2 (Cache 4 (Fin 8))) (q : Cache 4 Int) : Terms :=
  let column := fun i => sumI fun j => A.reach ((p.get i).get j) * q.get j
  ⟨A,sumI A.reach,max (column 0) (column 1)⟩

variable {r c : Nat}

/-- A row of cells has a common latitude, common envelope and one
shared support calculation per mesh vertex. -/
abbrev Group (r c : Nat) := Cache r (Cache c Packet)

def cards (f : Fin r → Fin c → Packet) : Group r c := cache fun i => cache (f i)

def accumulate {n d : Nat} (f : Fin n → Ledger d) :=
  Fin.foldl n (fun a i => a.add (f i)) (Ledger.empty d)

def invoice (P : Group r c) (V : Nets r c (Cache 8 Int)) (T : Terms)
    (m : Fin r → Fin c → Int) (e : Fin 9 → Fin 89) :=
  let a := sweep T.rows V
  let h := accumulate fun j =>
    accumulate fun k => put a j k ((P.get j).get k) T (m j k)
  Ledger.scatter e h

end Pool

end N18.Radial.MidCalc
