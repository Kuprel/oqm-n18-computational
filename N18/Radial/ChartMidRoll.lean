import N18.Radial.ChartMidDesk

namespace N18.Radial.Fast.Refine.Latitude.Roll

open Express

structure Buffer where
  rev : List Asset
  posted : Assets

def start : Assets := ⟨Sheet.zero 1,#[]⟩

def empty : Buffer := ⟨[],start⟩

/-- Process entries in the same order as the final fold over inventory. -/
def push (s : Buffer) (w : Weights) (m : Int) : Buffer :=
  let a := PriceRows.row w.low
  let b := PriceRows.row w.high
  let e := Asset.mk w m a b rfl rfl
  ⟨e::s.rev,Desk.enter s.posted e⟩

def pick (w : Two Int) (d : Floor) (q : Quad) (B : Buffer) :=
  let f := save2 q.keep
  let a := if d.f = 0 ∧ d.t = 0 then false else Posting.floorWins d q f
  let send (s : Buffer) (u v : Bool) :=
    let p := q.corner u v
    push s (p.weight (w.get u)) (if a then d.get u - p.fee else p.charge f.get)
  send (send (send (send B false false) false true) true false) true true

def cover : Nat → Spacing → Two Int → Floor → Quad → Buffer → Buffer
  | 0,_,w,d,q,B => pick w d q B
  | depth+1,W,w,d,q,B =>
    match q.cut false with
    | none => pick w d q B
    | some a =>
      let mid := Refine.Eager.midline q a
      let branch := fun s =>
        let V := W.branch a s
        cover depth V (save2 (Posting.weight V)) (d.branch a s) (q.branch mid a s)
      branch true (branch false B)

variable {r : Fin 13 → Nat} {c : Nat}

def collect (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let w := save2 (Posting.weight W)
      let d := Posting.ground H i W
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          let v : Cell r c := (g,⟨i,j⟩,k)
          let h := if g.1 && g.2 then d else ⟨0,0⟩
          cover Z.depth W w h (Basal.quad Z v) E) D) C) B) empty

def guides (A : Assets) (R : Reserve) (M : Market) (fuel : Nat) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  (Joint.rounds M z fuel A.mass A.active []).toArray

def settle {n : Nat} (xs : List Asset) (v : Sheet (n+1)) (R : Reserve) (M : Market) :=
  let S := xs.foldl (Desk.issue (PriceRows.table v)) ⟨Sheet.zero _,[]⟩
  let pr := M.actual ⟨S.cash,R.spare,R.zero,0,0⟩ 13500
  let P := PriceRows.table pr
  pr.passes pr && decide (S.allocations.foldl (fun m e => m + fee P e) 0 = 0)

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let A := collect Z H
  settle A.rev.reverse (Solve.flatten (guides A.posted R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Roll
