import N18.Majority.Fence

/-!
# Exact weights of the two vertical meshes

The common denominator clears all nonzero hat widths in the seven grids.
Divisibility is tested for each actual width. No spacing assumption is
required of the knots shared by the five kinds of partner.
-/
namespace N18.Majority
open Harmonic (U M)

def widthDen : Nat := 3275942670000000000
def valueDen : Nat := 24*U*widthDen

def Hat.good (h : Hat) := decide (0 < h.span ∧ widthDen % h.span = 0)

def Hat.part (h : Hat) (i : Pos) :=
  (if i = h.j.castSucc then h.l else 0) + (if i = h.j.succ then h.r else 0)

def Hat.units (h : Hat) (i : Pos) := h.w * (widthDen/h.span) * h.part i

def sweep {α : Type} (z : α → Nat) (test : α → Nat → Bool) (l : Nat) : List α → Bool
  | [] => true
  | [p] => test p (z p-l)
  | p::q::ps => test p (z q-l) && sweep z test (z p) (q::ps)

def northArea (p : North) (w : Nat) :=
  p.h.good && decide (p.h.w = w)

def tripleArea (n : Nat) (p : Triple) (w : Nat) :=
  p.h₁.good && p.h₂.good && p.h₃.good && p.h₄.good && p.h₅.good &&
    decide (p.h₁.w = 2*w ∧ p.h₂.w = w ∧ p.h₃.w = w ∧ p.h₄.w = 2*w ∧
      p.h₅.w = w ∧ p.roll ≤ n)

/-- Both endpoints of a northern interval use the same linear price segment. -/
def fitted (j : Fence.Seg) (p : North) :=
  let l := 3*Fence.L j
  let r := 3*Fence.R j
  decide (l ≤ p.b.z ∧ p.b.z ≤ r) &&
    (List.finRange 34).all fun i =>
      decide (p.h.part i * (r-l) = p.h.span *
        ((if i = Fence.index j.castSucc then r-p.b.z else 0) +
         (if i = Fence.index j.succ then p.b.z-l else 0)))

def cohabit (p q : North) :=
  (List.finRange 12).any (fun j => fitted j p && fitted j q)

def adjacentN : List North → Bool
  | [] | [_] => true
  | p::q::ps => cohabit p q && adjacentN (q::ps)

def weightsOK (g : Spec) :=
  decide ((g.ns.headD default).b.z = 0) &&
  decide ((g.ns.getLastD default).b.z = 3*U) &&
  decide ((g.ts.headD default).x = 0) &&
  decide ((g.ts.getLastD default).x = U) &&
  sweep (fun p => p.b.z) northArea 0 g.ns &&
  sweep Triple.x (tripleArea g.south.length) 0 g.ts && adjacentN g.ns

def northHats (g : Spec) := g.ns.map North.h
def tripleHats (p : Triple) := [p.h₁,p.h₂,p.h₃,p.h₄,p.h₅]
def partnerHats (g : Spec) := g.ts.flatMap tripleHats

def counts (hs : List Hat) : Vector Nat 34 :=
  .ofFn (fun i => (hs.map fun h => h.units i).sum)

def rawVec (w : Vector Nat 34) (i : Place) := w.get i.1

def feeZero (g : Spec) (fees : String) :=
  let b := fees.toUTF8
  (List.range g.tilts.length).all fun k =>
    let q := Packet.quoteAt b k
    (List.finRange 34).all fun i =>
      decide (0 < i.val ∧ i.val < 13) ||
      decide ((q i).a = 0 ∧ (q i).b = 0 ∧ (q i).c = 0)

def blank (m : Model) :=
  allPlaces.all fun i => decide (0 < i.1.val ∧ i.1.val < 13) ||
    allPlaces.all fun j => decide (m.mat false i j = 0 ∧ m.mat true i j = 0)

def pairTotal (b : Matrix) (v w : Place → Nat) : Nat :=
  (allPlaces.map fun i => (allPlaces.map fun j => b i j * v i * w j).sum).sum

def balances (v w : Place → Nat) (m : Model) :=
  blank m && decide (
    (pairTotal (m.mat false) v v + pairTotal (m.mat true) v w) * M +
      m.reserve * U * valueDen^2 = M * U * valueDen^2)

def auditMesh (g : Spec) (vs : List Vertex) (fs : List String) :=
  let a := counts (northHats g)
  let b := counts (partnerHats g)
  weightsOK g && decide (dotN reserveN (rawVec a) = weightDen*valueDen) &&
    vs.all (fun p => balances (rawVec a) (rawVec b) p.law) &&
    fs.all (feeZero g)

end N18.Majority
