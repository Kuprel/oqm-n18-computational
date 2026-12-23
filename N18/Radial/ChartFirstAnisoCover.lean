import N18.Radial.ChartFirstAnisoCache
import N18.Radial.ChartLatitudeRule

namespace N18.Radial.Fast.Refine.Latitude.Eager

variable {n : Nat} (pay : ByRule.Rule n)

/-- Reuse the full midpoint vectors for every charge below a subdivision. -/
def cover : Nat → Spacing → Floor → Quad → Book n → Book n
  | 0,W,d,q,B => pick pay W d q B
  | depth+1,W,d,q,B =>
    match q.cut false with
    | none => pick pay W d q B
    | some a =>
      let mid := Refine.Eager.midline q a
      let C := cover depth (W.branch a false) (d.branch a false) (q.branch mid a false) B
      cover depth (W.branch a true) (d.branch a true) (q.branch mid a true) C

variable {r : Fin 13 → Nat} {c : Nat}

def step (Z : Test r c) (H : Cache 13 Word) (B : Book n) (x : Cell r c) :=
  let W := Z.spacing x
  cover pay Z.depth W (Test.guarantee H x W) (Z.quad x) B

def collect (Z : Test r c) (H : Cache 13 Word) :=
  walk (step pay Z H) (Book.empty n)

/-- The single-sheet ledger records all costs before pricing. -/
def initial (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth : Nat) : Book 1 :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  collect (assign (fun _ _ => 0)) Z H

end N18.Radial.Fast.Refine.Latitude.Eager
