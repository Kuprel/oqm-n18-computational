import N18.Radial.ChartMidPages

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate
open Chart.Lattice (Layout)
open Shelf (Fences fences)

namespace Sweep
open Whole Tape
variable {k m : ℕ} {G : Layout}

def test (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Page G)
    (dual : Bool) (J : Reference) (η : ℚ) (P : Part G k m) :=
  let Y := Mat.read P.Y
  let H := Aggregate.move P.a (Mat.read F.U) (Mat.read F.D) Y
  let B := priceI J (Mat.read H)
  let A := together (pageCost V X P.bids dual B)
  let Q := joined Y (Mat.read H) F.b.get A dual C.get (Mat.read B)
  Mat.upper Q (threshold J η k P.a P.d) (multiplier P.scalar)

theorem test_eq (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m)
    (X : Quilt.Boxes G) (dual : Bool) (J : Reference) (η : ℚ) (P : Part G k m) :
    test V C F (rows X) dual J η P = Tape.inspect V C F X dual J η P := by
  simp only [test,page_eq,Tape.inspect]

def chain (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Page G)
    (dual : Bool) (J : Reference) (η : ℚ) :
    ℤ → List (Part G k m) → Bool
  | r, [] => decide (F.bound ≤ r)
  | r, P::ps => decide (P.a-P.d ≤ r) && test V C F X dual J η P &&
    chain V C F X dual J η (P.a+P.d) ps

theorem chain_eq (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m)
    (X : Quilt.Boxes G) (dual : Bool) (J : Reference) (η : ℚ) (r : ℤ)
    (ps : List (Part G k m)) :
    chain V C F (rows X) dual J η r ps = Tape.walk V C F X dual J η r ps := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih => simp only [chain,test_eq,Tape.walk,ih]

def candidate (V : Fences G) (g : Geometry) (X : Page G) (η : ℚ)
    (P : Whole.Plan G k m) :=
  let F := P.model
  decide (0 < F.bound) && F.okay g && F.radius g &&
    chain V g.z F X P.dual (Whole.start g F P.dual (lower P.dual P.a P.b)) η 0 P.left &&
    chain V g.z F X P.dual (Whole.start g F P.dual (upper P.dual P.a P.b)) η 0 P.right

theorem candidate_eq (V : Fences G) (g : Geometry) (X : Quilt.Boxes G)
    (η : ℚ) (P : Whole.Plan G k m) :
    candidate V g (rows X) η P = Tape.accept V g X η P := by
  simp only [candidate,chain_eq,Tape.accept]

def travel (V : Fences G) (g : Geometry) (X : Page G) (η : ℚ)
    (b : ℕ) : ℕ → List (Stage G) → Bool
  | _,[] => false
  | a,h::t =>
    decide (h.plan.a = a) && candidate V g X η h.plan &&
      (if t.isEmpty then decide (h.plan.b = b) else travel V g X η b h.plan.b t)

theorem travel_eq (V : Fences G) (g : Geometry) (X : Quilt.Boxes G)
    (η : ℚ) (b a : ℕ) (L : List (Stage G)) :
    travel V g (rows X) η b a L = Tape.path V g X η b a L := by
  induction L generalizing a with
  | nil => rfl
  | cons h t ih => simp only [travel,candidate_eq,Tape.path,ih]

def batch (w : Site) (n : ℕ) (G : Layout) (L : List (Request G)) :=
  let X := Shelf.board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := Shelf.fences G
  let Y := rows X
  Quilt.ready X && L.all fun r => travel V g Y r.margin r.high r.low r.stages

theorem batch_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    {L : List (Request G)} (h : batch w n G L) : complete w L := by
  apply Tape.batch_ok hw ht hn
  simpa only [batch,travel_eq,Tape.batch] using h

end Sweep

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
