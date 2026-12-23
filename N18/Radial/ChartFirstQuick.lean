import N18.Radial.ChartFirstRowCache

namespace N18.Radial.Fast.Refine


namespace Quick
variable {n : Nat}

/-- A small-integer rank estimate. This table is used only to propose a
pair of ranks. The exact ledger checks the payment on that pair. -/
structure Guide (n : Nat) where
  data : Array UInt64
  size : data.size = n*132

@[inline] def word (x : Int) : UInt64 := x.toNat.toUInt64

def guide (P : Sheet n) : Guide n :=
  ⟨P.data.map word,by rw [Array.size_map,P.size]⟩

structure SixWords where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64

def row (p : Slot → Int) : SixWords :=
  ⟨word (p (true,0)),word (p (true,1)),word (p (true,2)),
   word (p (false,0)),word (p (false,1)),word (p (false,2))⟩

@[inline] def Guide.get (P : Guide n) (k : Fin n) (i : Fin 22) (b : Fin 6) : UInt64 :=
  P.data[k.val*132+i.val*6+b.val]'(by rw [P.size]; omega)

@[inline] def six (P : Guide n) (k : Fin n) (i : Fin 22) (v : SixWords) : UInt64 :=
  v.a * P.get k i 0 + v.b * P.get k i 1 + v.c * P.get k i 2 +
  v.d * P.get k i 3 + v.e * P.get k i 4 + v.f * P.get k i 5

def quote (P : Guide n) (first second : Fin 22) (a b : SixWords) (k : Fin n) : UInt64 :=
  (six P k first a + six P k second b + 1048575) >>> 20

def pick (i j : Fin n) (x y : UInt64) (m w : Int) :=
  Dense.split i j x.toNat y.toNat m w

def search (P : Guide n) (first second : Fin 22) (a b : SixWords)
    (m w : Int) (target : UInt64) :
    Nat → Fin n → Fin n → UInt64 → UInt64 → Piece n
  | 0,i,j,x,y => pick i j x y m w
  | fuel+1,i,j,x,y =>
    if j.val ≤ i.val + 1 then pick i j x y m w else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      let z := quote P first second a b k
      if z ≤ target then search P first second a b m w target fuel k j z y
      else search P first second a b m w target fuel i k x z

def offer (P : Guide (n+1)) (u : Weights) (m : Int) : Piece (n+1) :=
  if m < 0 then ⟨0,0,u.weight⟩ else
    let target := word m
    let a := row u.low
    let b := row u.high
    let top := Fin.last n
    let y := quote P u.first u.second a b top
    if y ≤ target then ⟨top,top,u.weight⟩ else
      let x := quote P u.first u.second a b 0
      if target < x then ⟨0,0,u.weight⟩
      else search P u.first u.second a b m u.weight target 16 0 top x y

def assign (P : Guide (n+1)) (B : Book (n+1)) (w : Weights) (m : Int) :=
  Dense.push B w (offer P w m) m

end Quick

end N18.Radial.Fast.Refine
