import N18.Radial.ChartMidSharedCharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate
open Chart.Lattice (Layout)
open Shelf (Fences fences)

namespace Tape
open Whole

variable {k m : ℕ} {G : Layout}

def inspect (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Quilt.Boxes G) (dual : Bool)
    (J : Reference) (η : ℚ) (P : Part G k m) :=
  let Y := Mat.read P.Y
  let H := Aggregate.move P.a (Mat.read F.U) (Mat.read F.D) Y
  let B := priceI J (Mat.read H)
  let A := together (due V X P.bids dual (Mat.read B))
  let Q := joined Y (Mat.read H) F.b.get A dual C.get (Mat.read B)
  Mat.upper Q (threshold J η k P.a P.d) (multiplier P.scalar)

theorem inspect_eq (w : Site) (n : ℕ) (C : Fast.Cache 88 ℤ) (F : Factor k m)
    (dual : Bool) (J : Reference) (η : ℚ) (P : Part G k m) :
    inspect (fences G) C F (Quilt.sheet G w n) dual J η P =
      Shelf.inspect C F (Quilt.sheet G w n) dual J η P := by
  simp only [inspect,due_eq,Shelf.inspect]

def walk (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Quilt.Boxes G) (dual : Bool) (J : Reference) (η : ℚ) :
    ℤ → List (Part G k m) → Bool
  | r, [] => decide (F.bound ≤ r)
  | r, P::ps => decide (P.a-P.d ≤ r) && inspect V C F X dual J η P &&
    walk V C F X dual J η (P.a+P.d) ps

theorem walk_eq (w : Site) (n : ℕ) (C : Fast.Cache 88 ℤ) (F : Factor k m)
    (dual : Bool) (J : Reference) (η : ℚ) (r : ℤ) (ps : List (Part G k m)) :
    walk (fences G) C F (Quilt.sheet G w n) dual J η r ps =
      Shelf.walk C F (Quilt.sheet G w n) dual J η r ps := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih => simp only [walk,Shelf.walk,inspect_eq,ih]

def accept (V : Fences G) (g : Geometry) (X : Quilt.Boxes G) (η : ℚ) (P : Whole.Plan G k m) :=
  let F := P.model
  decide (0 < F.bound) && F.okay g && F.radius g &&
    walk V g.z F X P.dual (Whole.start g F P.dual (lower P.dual P.a P.b)) η 0 P.left &&
    walk V g.z F X P.dual (Whole.start g F P.dual (upper P.dual P.a P.b)) η 0 P.right

theorem accept_eq (w : Site) (n : ℕ) (g : Geometry) (η : ℚ) (P : Whole.Plan G k m) :
    accept (fences G) g (Quilt.sheet G w n) η P = Shelf.accept g (Quilt.sheet G w n) η P := by
  simp only [accept,walk_eq,Shelf.accept]

def route (V : Fences G) (g : Geometry) (X : Quilt.Boxes G) (η : ℚ) (b : ℕ) :
    ℕ → List (Whole.Plan G k m) → Bool
  | a, [] => decide (a = b)
  | a, P::ps => decide (P.a = a) && accept V g X η P &&
    (if ps.isEmpty then decide (P.b = b) else route V g X η b P.b ps)

theorem route_eq (w : Site) (n : ℕ) (g : Geometry) (η : ℚ) (a b : ℕ)
    (ps : List (Whole.Plan G k m)) :
    route (fences G) g (Quilt.sheet G w n) η b a ps =
      Shelf.route g (Quilt.sheet G w n) η b a ps := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp only [route,Shelf.route,accept_eq,ih]

def check (w : Site) (n : ℕ) (G : Layout) (η : ℚ) (a b : ℕ) (ps : List (Whole.Plan G k m)) :=
  let X := Shelf.board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := fences G
  !ps.isEmpty && Quilt.ready X && route V g X η b a ps

theorem check_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    {ps : List (Whole.Plan G k m)} {η : ℚ} {a b : ℕ}
    (h : check w n G η a b ps) : w.Check a b η := by
  simp only [check,Shelf.board_eq,Shelf.sheet_eq,route_eq] at h
  apply Shelf.check_ok hw ht hn (ps := ps)
  simpa only [Shelf.check,Shelf.board_eq,Shelf.sheet_eq] using h

end Tape

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
