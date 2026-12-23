import N18.Radial.ChartFirstEager

namespace N18.Radial.Fast.Refine

namespace Dense
variable {n : Nat}

/-- Inline a six-word block. This avoids repeatedly rebuilding axis pairs
and re-evaluating the common offset during a rank search. -/
@[inline] def within (P : Sheet n) (k : Fin n) (j : Fin 22) (b : Fin 6) :=
  P.data[k.val*132+(j.val*6+b.val)]'(by rw [P.size]; omega)

@[inline] def six (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → Int) :=
  let a := v (true,0) * within P k j 0
  let b := v (true,1) * within P k j 1
  let c := v (true,2) * within P k j 2
  let d := v (false,0) * within P k j 3
  let e := v (false,1) * within P k j 4
  let f := v (false,2) * within P k j 5
  (a+(b+c)) + (d+(e+f))

def quote (P : Sheet n) (w : Weights) (k : Fin n) :=
  up (six P k w.first w.low + six P k w.second w.high) 1048576

def price (P : Sheet n) (w : Weights) (k : Fin n) :=
  up (six P k w.first w.low + six P k w.second w.high) Word.unit

def split (i j : Fin n) (x y m w : Int) : Piece n :=
  let v := if x ≤ m ∧ m < y then up ((y-m)*w) (y-x) else w
  ⟨i,j,max 0 (min v w)⟩

def bracket (cost : Fin n → Int) (m w : Int) :
    Nat → Fin n → Fin n → Int → Int → Piece n
  | 0,i,j,x,y => split i j x y m w
  | fuel+1,i,j,x,y =>
    if j.val ≤ i.val + 1 then split i j x y m w else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      let z := cost k
      if z ≤ m then bracket cost m w fuel k j z y else bracket cost m w fuel i k x z

def choose (cost : Fin (n+1) → Int) (m w : Int) : Piece (n+1) :=
  let top := Fin.last n
  let y := cost top
  if y ≤ m then ⟨top,top,w⟩ else bracket cost m w 16 0 top (cost 0) y


@[inline] def increment (P : Sheet n) (k : Fin n) (j : Fin 22) (b : Fin 6) (x : Int) : Sheet n :=
  ⟨P.data.modify (k.val*132+(j.val*6+b.val)) (· + x),by rw [Array.size_modify,P.size]⟩

def scatter (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → Int) (m : Int) :=
  let a := increment P k j 0 (prodUp m (v (true,0)))
  let b := increment a k j 1 (prodUp m (v (true,1)))
  let c := increment b k j 2 (prodUp m (v (true,2)))
  let d := increment c k j 3 (prodUp m (v (false,0)))
  let e := increment d k j 4 (prodUp m (v (false,1)))
  increment e k j 5 (prodUp m (v (false,2)))

def deposit (P : Sheet n) (k : Fin n) (w : Weights) (m : Int) :=
  if m = 0 then P else
    let l := scatter P k w.first w.low m
    scatter l k w.second w.high m

def push (B : Book n) (w : Weights) (s : Piece n) (m : Int) : Book n :=
  let L := deposit B.table s.lo w s.amount
  let H := deposit L s.hi w (w.weight-s.amount)
  ⟨H,⟨w,s,m*w.weight⟩::B.entries⟩

def assign (P : Sheet (n+1)) (B : Book (n+1)) (w : Weights) (m : Int) :=
  push B w (choose (quote P w) m w.weight) m

def settle (P : Sheet (n+1)) (W : Spacing) (q : Quad) (B : Book (n+1)) :=
  let w := save2 W.weight
  let signs := q.signs
  let step (D : Book (n+1)) (u v : Bool) :=
    let a := q.corner u v
    assign P D (a.weight (w.get u)) (a.charge signs)
  step (step (step (step B false false) false true) true false) true true

def process (extra : Bool) (P : Sheet (n+1)) :
    Nat → Spacing → Quad → Book (n+1) → Book (n+1)
  | 0,W,q,B => settle P W q B
  | depth+1,W,q,B =>
    match q.cut extra with
    | none => settle P W q B
    | some along =>
      let m := Eager.midline q along
      let C := process extra P depth (W.branch along false) (q.branch m along false) B
      process extra P depth (W.branch along true) (q.branch m along true) C

def collect {r : Fin 13 → Nat} {c : Nat} (Z : Test r c) (P : Sheet (n+1)) :=
  walk (fun B v => process Z.extra P Z.depth (Z.spacing v) (Z.quad v) B) (Book.empty (n+1))

def cost (V : Sheet n) (a : Charge n) :=
  let m := a.piece.amount
  let w := a.weights
  let low := if m == 0 then 0 else price V w a.piece.lo * m
  let high := if m == w.weight then 0 else price V w a.piece.hi * (w.weight - m)
  max 0 (low + high - a.available)

def score {r : Fin 13 → Nat} {k : Nat}
    (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,signedData noLoss D I c t J,dy,gamma,extra,depth⟩
  let B := collect Z P
  let V := B.prices U M q
  V.passes V && fits (B.entries.foldl (fun z a => z + cost V a) 0)

end Dense

end N18.Radial.Fast.Refine
