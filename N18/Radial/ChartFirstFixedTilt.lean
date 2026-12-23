import N18.Radial.ChartFirstCap
import N18.Radial.ChartFirstLimbShelf

namespace N18.Radial.Fast.Refine


namespace FixedTilt

/-- In each active chart the bias and tilt widths vanish. Test this at
the projected point before omitting the derivatives with respect to them. -/
def quiet (G : Geometry) (i : Pair) :=
  (G.dc i).isZero && (G.dw i).isZero && (G.ddw i i).isZero

def stationary (G : Geometry) :=
  quiet G (false,false) && quiet G (false,true) && quiet G (true,false) && quiet G (true,true)

def partials (a : Library) (s : Edges.Shelf) (l : Lookup) (p : Edges.Request) :=
  let x := (Edges.measure a.dx l s.x₀ s.x₁ p).mix
  let z := (Edges.measure a.dxx l s.xx₀ s.xx₁ p).mix
  let v := (Edges.measure a.val l s.v₀ s.v₁ p).mix
  Partials.mk v x z Word.zero Word.zero Word.zero Word.zero

def sample (A : Triple Library) (S : Triple Edges.Shelf) (l : Lookup) (p : Edges.Request) :=
  Triple.mk (partials A.base S.base l p) (partials A.lat S.lat l p) (partials A.axis S.axis l p)

def fixed (G : Geometry) (B : Triple Partials) :=
  let P := Partials.mk Word.zero (B.hull G.z G.u Partials.x) (B.hull G.z G.u Partials.xx)
    Word.zero Word.zero Word.zero Word.zero
  let d := save4 (Limb.diagonalAt G B P)
  Enclosure.mk Word.zero (fun _ => Word.zero) (fun i _ => at4 d i)

def bound (G : Geometry) (A : Triple Library) (S : Triple Edges.Shelf) (l : Lookup)
    (p : Edges.Request) :=
  if stationary G then fixed G (sample A S l p) else Limb.bound G A S l p

def atVertex (U : RowFrame) (J : Edges.Store) (y : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let S := U.samples y
  let p := save2 fun a => Edges.request (S.get a).nearVertex.route
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a =>
      let M := S.get a
      Corners.mk (M.value t A.z) (bound M.g t (J.get b) M.nearVertex (p.get a))
  save4 fun g => save2 fun a => noLoss A R.W g a ((x.get g.1).get a)

def field {r : Fin 13 → Nat} {c : Nat}
    (D : Board r c) (A : Input) (b t : Word) (J : Edges.Store) : Signed r c :=
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      cache fun k => atVertex row J (D.x.get k)

variable {n k : Nat} {r : Fin 13 → Nat}

def assign (P : Quick.Guide (n+1)) (B : Book (n+1)) (w : Weights) (m : Int) :=
  let s := Quick.offer P w m
  Book.mk (Limb.update B.table w s) (⟨w,s,m*w.weight⟩::B.entries)

def cost (V : Sheet n) (a : Charge n) :=
  max 0 (Limb.numerator a.weights a.piece V - a.available)

def score (dual : Bool) (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (M : Market) (W : Sheet 1) (X : Signed (fun i => r i+1) (k+1))
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := ByRule.collect Z (assign (Quick.guide P))
  let V := if dual then Cap.prices B U M W q else B.prices U M q
  V.passes V && fits (B.entries.foldl (fun z a => z + cost V a) 0)

def atPoint (dual : Bool) (D : Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : Nat)
    (gamma : Word) (fits : Int → Bool) :=
  score dual D U dy M W (field D I c t J) P extra depth q gamma fits

end FixedTilt

end N18.Radial.Fast.Refine
