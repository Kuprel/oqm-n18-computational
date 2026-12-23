import N18.Radial.ChartNorthRun
import N18.Radial.ChartFirstByRule

namespace N18.Radial.Fast.Refine.Latitude

variable {r : Fin 13 → Nat} {c n : Nat}

def send (pay : ByRule.Rule n) (w : Bool → Bool → Weights)
    (m : Bool → Bool → Int) (B : Book n) : Book n :=
  let post (D : Book n) (a b : Bool) := pay D (w a b) (m a b)
  post (post (post (post B false false) false true) true false) true true

def floorPost (pay : ByRule.Rule n) (W : Spacing) (d : Floor) (q : Quad) (B : Book n) :=
  let w := save2 W.weight
  send pay (fun u v => (q.corner u v).weight (w.get u))
    (fun u v => d.get u - (q.corner u v).fee) B

def pricePost (pay : ByRule.Rule n) (W : Spacing) (q : Quad) (B : Book n) :=
  let w := save2 W.weight
  let s := q.keep
  send pay (fun u v => (q.corner u v).weight (w.get u))
    (fun u v => (q.corner u v).charge s) B

def pick (pay : ByRule.Rule n) (W : Spacing) (d : Floor) (q : Quad) (B : Book n) :=
  if q.swap d then floorPost pay W d q B else pricePost pay W q B

def cover (pay : ByRule.Rule n) :
    Nat → Spacing → Floor → Quad → Book n → Book n
  | 0,W,d,q,B => pick pay W d q B
  | depth+1,W,d,q,B =>
    match q.cut false with
    | none => pick pay W d q B
    | some a =>
      let mid := q.midline a
      let C := cover pay depth (W.branch a false) (d.branch a false) (q.branch mid a false) B
      cover pay depth (W.branch a true) (d.branch a true) (q.branch mid a true) C

def step (Z : Test r c) (H : Cache 13 Word) (pay : ByRule.Rule n)
    (B : Book n) (x : Cell r c) :=
  let W := Z.spacing x
  cover pay Z.depth W (Test.guarantee H x W) (Z.quad x) B

def collect (Z : Test r c) (H : Cache 13 Word) (pay : ByRule.Rule n) :=
  walk (step Z H pay) (Book.empty n)

def assign (select : Weights → Int → Fin n) : ByRule.Rule n :=
  fun B w m =>
    let k := select w m
    B.push w ⟨k,k,w.weight⟩ m

end N18.Radial.Fast.Refine.Latitude
