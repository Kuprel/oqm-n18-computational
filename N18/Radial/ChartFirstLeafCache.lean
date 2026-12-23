import N18.Radial.ChartFirstPosting
import N18.Radial.ChartFirstBolt

namespace N18.Radial.Fast.Refine.Latitude.Posting
open ShortProduct

variable {r : Fin 13 → Nat} {c n : Nat}

def side (W : Spacing) (s : Bool) :=
  let p := W.ends.get s
  let a := (Bolt.mul W.dy p.l).half
  let b := Spacing.sixth (Bolt.mul (Bolt.mul p.z W.dy) W.dy)
  if s then a.sumB b else a.subB b

def weight (W : Spacing) (s : Bool) :=
  max 1 (up ((side W s).b*65536) (2*W.cols))

def floorWins (d : Floor) (q : Quad) (f : Two Bool) :=
  let test (u v : Bool) :=
    let p := q.corner u v
    decide (p.charge f.get < d.get u - p.fee)
  test false false || test false true || test true false || test true true

def pick (pay : ByRule.Rule n) (w : Two Int) (d : Floor) (q : Quad) (B : Book n) :=
  let f := save2 q.keep
  let a := if d.f = 0 ∧ d.t = 0 then false else floorWins d q f
  send pay (fun u v => (q.corner u v).weight (w.get u))
    (fun u v => if a then d.get u - (q.corner u v).fee
      else (q.corner u v).charge f.get) B

def cover (pay : ByRule.Rule n) :
    Nat → Spacing → Two Int → Floor → Quad → Book n → Book n
  | 0,_,w,d,q,B => pick pay w d q B
  | depth+1,W,w,d,q,B =>
    match q.cut false with
    | none => pick pay w d q B
    | some a =>
      let mid := Refine.Eager.midline q a
      let branch := fun s =>
        let V := W.branch a s
        cover pay depth V (save2 (weight V)) (d.branch a s) (q.branch mid a s)
      branch true (branch false B)

def spacing (Z : Test r c) (i : Fin 13) (j : Fin (r i)) : Spacing :=
  let p := Z.board.table.get i
  let ends := save2 fun s =>
    let v := p.get (endpoint j s)
    Ridge.mk v.z v.l
  ⟨Z.dy.get i,c,ends⟩

def ground (H : Cache 13 Word) (i : Fin 13) (W : Spacing) :=
  save2 fun s => max 0 (Bolt.mul (H.get i) (W.ends.get s).z).a

/-- The width, corner weights and baseline at a given latitude
are common to all longitudes and both sign choices. -/
def collect (Z : Test r c) (H : Cache 13 Word) (pay : ByRule.Rule n) :=
  Fin.foldl 13 (fun B i =>
    Fin.foldl (r i) (fun C j =>
      let W := spacing Z i j
      let w := save2 (weight W)
      let d := ground H i W
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          let v : Cell r c := (g,⟨i,j⟩,k)
          let h := if g.1 && g.2 then d else ⟨0,0⟩
          cover pay Z.depth W w h (Basal.quad Z v) E) D) C) B) (Book.empty n)

def test (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth : Nat)
    (v : Sheet (n+1)) (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  score (collect Z H (post (PriceRows.table v))) R M

end N18.Radial.Fast.Refine.Latitude.Posting
