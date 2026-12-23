import N18.Radial.ChartFirstLeafCache

namespace N18.Radial.Fast.Refine.Latitude.Solve

variable {r : Fin 13 → Nat} {c n : Nat}

/-- Keep the unscaled allowance at each corner so the final booking
can be rebuilt without reconstructing the quadrature. -/
def gather : ByRule.Rule 1 := fun B w m =>
  let a := PriceRows.row w.low
  let b := PriceRows.row w.high
  ⟨Posting.deposit B.table 0 w a b,⟨w,⟨0,0,0⟩,m⟩::B.entries⟩

def rebuild (pay : ByRule.Rule n) (B : Book 1) : Book n :=
  B.entries.reverse.foldl (fun C e => pay C e.weights e.available) (Book.empty n)

def ask (M : Market) (z D : Sheet 1) : Sheet 1 :=
  Sheet.tabulate fun _ i => M.price z (D.atKey 0) i

structure Bidder where
  w : Weights
  a : PriceRows.Block
  b : PriceRows.Block
  m : Int

def bidder (e : Charge 1) : Bidder :=
  let w := e.weights
  ⟨w,PriceRows.row w.low,PriceRows.row w.high,e.available⟩

abbrev Active := Array Bidder

def remove (V : PriceRows.Table 1) (s : Sheet 1 × Active) (e : Bidder) :=
  if PriceRows.quote V e.w e.a e.b 0 ≤ e.m then
    (Posting.deposit s.1 0 e.w e.a e.b,s.2)
  else (s.1,s.2.push e)

def minus (D G : Sheet 1) : Sheet 1 :=
  Sheet.tabulate fun _ i => D.atKey 0 i - G.atKey 0 i

/-- A candidate sequence of price ceilings on successively smaller
populations. Soundness only uses the fresh settlement in verify. -/
def iterate (M : Market) (z : Sheet 1) :
    Nat → Sheet 1 → Active → List (Sheet 1) → List (Sheet 1)
  | 0,D,_,vs => ask M z D :: vs
  | fuel+1,D,xs,vs =>
    let V := ask M z D
    if xs.isEmpty then V::vs else
      let out := xs.foldl (remove (PriceRows.table V)) (Sheet.zero 1,#[])
      if out.2.size = xs.size then V::vs else
        iterate M z fuel (minus D out.1) out.2 (V::vs)

def guides (B : Book 1) (R : Reserve) (M : Market) (fuel : Nat) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  let xs := B.entries.foldl (fun (ys : Active) e =>
    if e.available = 0 then ys else ys.push (bidder e)) #[]
  (iterate M z fuel B.table xs []).toArray

def flatten (vs : Array (Sheet 1)) : Sheet (vs.size - 1 + 1) :=
  Sheet.tabulate fun k i => (vs[k.val]?.getD (Sheet.zero 1)).atKey 0 i

def verify (B : Book 1) (v : Sheet (n+1)) (R : Reserve) (M : Market) :=
  score (rebuild (Posting.post (PriceRows.table v)) B) R M

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let B := Posting.collect Z H gather
  verify B (flatten (guides B R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Solve
