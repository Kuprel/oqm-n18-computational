import N18.Radial.ChartTinyDeltaBlocks

namespace N18.Radial.TinyNative.Delta


def tariff (t : Vec) (b : Bool) (j : Key) : Rat :=
  if j.val < 9 then if b then t j else 1 else 0

def quota (b : Bool) : Rat := if b then 27/2000 else 99/2000

/-- Greedy choice of the Lagrange multiplier. Any nonnegative multiplier
gives a valid bound, so tie handling is numerically immaterial. -/
def probePrice : List (Rat × Rat) → Rat → Rat
  | [],_ => 0
  | q::qs,x => if x ≤ q.2 then q.1 else probePrice qs (x-q.2)

def proposal (t : Vec) (b : Bool) (c : Values) (a : Axis → Rat) :=
  let qs := (List.finRange 9).flatMap fun i =>
    let k : Key := ⟨i.val, by omega⟩
    let z := tariff t b k
    if z = 0 then []
    else (List.finRange 3).filterMap fun j =>
      let v := entry c (k,true,j)
      if v = 0 then none else some (a (k,true,j) / z, 2*z*v)
  probePrice (qs.mergeSort fun u v => u.1 ≥ v.1) (quota b)

def dual (t : Vec) (b : Bool) (c : Values) (a : Axis → Rat) (lam : Rat) :=
  let x := max 0 lam
  x*quota b + sum fun j =>
    let v := entry c j
    if v = 0 then 0 else max 0 (a j - x*tariff t b j.1) * v

def optionCost (t : Vec) (b : Bool) (c : Values) (a : Axis → Rat) :=
  dual t b c a (proposal t b c a)

def cost (t : Vec) (U : Cells) (c : Values) : Values :=
  create fun i =>
    let a := U i
    min (optionCost t true c a) (optionCost t false c a)

def sweep (t : Vec) (U : Cells) :
    Nat → Values → List Block → List Block
  | 0,_,bs => bs
  | n+1,c,bs =>
    let m := update c bs
    let v := cost t U m
    sweep t U n m (sift bs v)

def seed (c : Vec) : Values :=
  create fun i => weight i.2 * c i.1

end N18.Radial.TinyNative.Delta
