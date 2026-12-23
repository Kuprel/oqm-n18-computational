import N18.Radial.ChartTinyDeltaGram

namespace N18.Radial.TinyNative.Delta

namespace Rank

def newton (x : Nat) : Nat → Nat → Nat
  | 0,y => y
  | n+1,y => newton x n ((y+x/y)/2)

def root (x : Int) := Int.ofNat (newton x.toNat 24 (2^(x.toNat.log2/2+1)))

def sqrtValue (x : Rat) := (root (x * denomination * denomination).floor : Rat) / denomination

def order : List Axis :=
  (List.finRange 22).flatMap fun k => [(k,true,0),(k,true,1),(k,true,2)]

/-- Construct candidate factors by rounded Cholesky elimination. -/
def append (A : Axis → Axis → Int) (X : IntRows) (i : Axis) :=
  let y := (order.take (levelOf i)).foldl (fun v j =>
    let r := basis X j
    let a := A i j - dot v r (List.range (levelOf j))
    v.push (a / raw r (levelOf j))) (#[] : Array Int)
  let b := A i i - dot y y (List.range (levelOf i))
  X.push (y.push (root b))

def factor (U : Cells) (D u : Values) :=
  let A := fun i j => ((target U D u i j - 1/1000000000000) *
    denomination * denomination).floor
  order.foldl (append A) #[]

structure Model where
  D : Values
  u : Values

def model (U : Cells) (w r : Values) (b : Rat) : Model :=
  let p := perron U w r
  let y := contract U (create fun i => entry p i * entry r i)
  let T := sum fun i => entry p i * entry p i * entry w i * entry r i
  let z := heightPrice (create fun i => entry y i / (entry p i * entry w i))
  let s := sqrtValue ((z - b + 1/100000) / T)
  let D := create fun i => b * entry w i / entry r i
  let u := create fun i => toQ (s * entry p i * entry w i * scale).floor
  ⟨D,u⟩

end Rank

end N18.Radial.TinyNative.Delta
