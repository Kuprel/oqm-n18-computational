import N18.Radial.ChartMidParse

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate
open Chart.Lattice (Layout)

namespace Shelf
open Whole

variable {k m : ℕ} {G : Layout}

def inspect (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Quilt.Boxes G) (dual : Bool)
    (J : Reference) (η : ℚ) (P : Part G k m) :=
  let Y := Mat.read P.Y
  let H := Aggregate.move P.a (Mat.read F.U) (Mat.read F.D) Y
  let B := priceI J (Mat.read H)
  let A := together (Quilt.due X P.bids dual (Mat.read B))
  let Q := joined Y (Mat.read H) F.b.get A dual C.get (Mat.read B)
  Mat.upper Q (threshold J η k P.a P.d) (multiplier P.scalar)


theorem inspect_eq (F : Factor k m) (X : Quilt.Boxes G) (dual : Bool)
    (J : Reference) (η : ℚ) (P : Part G k m) :
    inspect (Fast.cache Whole.z) F X dual J η P = Whole.inspect F X dual J η P := by
  have e : (Fast.cache Whole.z).get = Whole.z := funext (Fast.cache_ok Whole.z)
  simp only [inspect,e,Whole.inspect]

def walk (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Quilt.Boxes G) (dual : Bool) (J : Reference) (η : ℚ) :
    ℤ → List (Part G k m) → Bool
  | r, [] => decide (F.bound ≤ r)
  | r, P::ps => decide (P.a-P.d ≤ r) && inspect C F X dual J η P &&
    walk C F X dual J η (P.a+P.d) ps


theorem walk_eq (F : Factor k m) (X : Quilt.Boxes G) (dual : Bool)
    (J : Reference) (η : ℚ) (d : ℤ) (ps : List (Part G k m)) :
    walk (Fast.cache Whole.z) F X dual J η d ps = Whole.walk F X dual J η d ps := by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih => simp only [walk,Whole.walk,inspect_eq,ih]

def accept (g : Geometry) (X : Quilt.Boxes G) (η : ℚ) (P : Whole.Plan G k m) :=
  let F := P.model
  decide (0 < F.bound) && F.okay g && F.radius g &&
    walk g.z F X P.dual (Whole.start g F P.dual (lower P.dual P.a P.b)) η 0 P.left &&
    walk g.z F X P.dual (Whole.start g F P.dual (upper P.dual P.a P.b)) η 0 P.right


theorem accept_eq (w : Site) (X : Quilt.Boxes G) (η : ℚ) (P : Whole.Plan G k m) :
    accept (data w) X η P = Whole.accept (data w) X η P := by
  have h : (data w).z = Fast.cache Whole.z := rfl
  simp only [accept,h,walk_eq,Whole.accept]

def route (g : Geometry) (X : Quilt.Boxes G) (η : ℚ) (b : ℕ) :
    ℕ → List (Whole.Plan G k m) → Bool
  | a, [] => decide (a = b)
  | a, P::ps => decide (P.a = a) && accept g X η P &&
    (if ps.isEmpty then decide (P.b = b) else route g X η b P.b ps)


theorem route_eq (w : Site) (X : Quilt.Boxes G) (η : ℚ) (a b : ℕ)
    (ps : List (Whole.Plan G k m)) :
    route (data w) X η b a ps = Whole.route (data w) X η b a ps := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp only [route,Whole.route,accept_eq,ih]

def execute (w : Site) (n : ℕ) (G : Layout) (η : ℚ) (a b : ℕ)
    (ps : List (Whole.Plan G k m)) :=
  let X := sheet G w n
  let g := geometry labels w
  !ps.isEmpty && Quilt.ready X && route g X η b a ps

theorem execute_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    {ps : List (Whole.Plan G k m)} {η : ℚ} {a b : ℕ}
    (h : execute w n G η a b ps) : w.Check a b η := by
  simp only [execute,sheet_eq,geometry_eq,route_eq] at h
  exact Whole.execute_ok hw ht hn h

end Shelf

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
