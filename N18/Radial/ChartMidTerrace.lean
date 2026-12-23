import N18.Radial.ChartMidFunds

namespace N18.Radial.Fast.Refine.Latitude.Terrace

open Express

/-- The three distinct choices of new spacing are shared across longitudes.
An unused child is never built. -/
inductive Tree where
  | leaf (w : Two Int) (d : Floor) : Tree
  | fork (w : Two Int) (d : Floor)
      (south north across : Thunk Tree) : Tree

@[noinline] def prepare : (n : Nat) → Spacing → Floor → Tree
  | 0,W,d => .leaf (save2 (Posting.weight W)) d
  | n+1,W,d =>
    .fork (save2 (Posting.weight W)) d
      (Thunk.mk fun _ => prepare n (W.branch true false) (d.branch true false))
      (Thunk.mk fun _ => prepare n (W.branch true true) (d.branch true true))
      (Thunk.mk fun _ => prepare n (W.branch false false) d)

def baseLine (use : Bool) (d : Floor) : Floor := if use then d else ⟨0,0⟩

def push (s : List Asset) (w : Weights) (m : Int) :=
  Asset.mk w m (PriceRows.row w.low) (PriceRows.row w.high) rfl rfl :: s

def pick (w : Two Int) (d : Floor) (q : Quad) (B : List Asset) :=
  let f := save2 q.keep
  let a := if d.f = 0 ∧ d.t = 0 then false else Posting.floorWins d q f
  let send (s : List Asset) (u v : Bool) :=
    let p := q.corner u v
    push s (p.weight (w.get u)) (if a then d.get u - p.fee else p.charge f.get)
  send (send (send (send B false false) false true) true false) true true

def cover : Nat → Tree → Bool → Quad → List Asset → List Asset
  | _,.leaf w d,use,q,B => pick w (baseLine use d) q B
  | 0,.fork w d _ _ _,use,q,B => pick w (baseLine use d) q B
  | n+1,.fork w d s t u,use,q,B =>
    match q.cut false with
    | none => pick w (baseLine use d) q B
    | some a =>
      let mid := Refine.Eager.midline q a
      let branch := fun b =>
        let sub := if a then (if b then t.get else s.get) else u.get
        cover n sub use (q.branch mid a b)
      branch true (branch false B)

variable {r : Fin 13 → Nat} {c : Nat}

def collect (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let shared := prepare Z.depth W (Posting.ground H i W)
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          let v : Cell r c := (g,⟨i,j⟩,k)
          cover Z.depth shared (g.1 && g.2) (Basal.quad Z v) E) D) C) B) []

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := (collect Z H).reverse
  Chunks.settle xs (Solve.flatten (Chunks.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Terrace
