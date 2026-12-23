import N18.Radial.ChartMidFuelSweep
import N18.Radial.ChartMidBareProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate
open Chart.Lattice (Layout)
open Shelf (Fences fences)

namespace Sprint
open Whole Tape
open N18.Radial.Fast (at4)
open Turbo (basis shifts)
variable {k m : ℕ} {G : Layout}

def debit (b : Fuel.Basis) (V : Shelf.Fences G) (Y : Page G) (m : Quilt.Marks G)
    (dual : Bool) (B : Mat 88 (k+1)) (s : Fast.Pair) :=
  Pool.accumulate fun i =>
    let p := at4 (b.slots.get i) s
    Bare.charge (at4 (Y.get i) s) (at4 (V.get i) s) (Fuel.terms b p dual B)
      (fun j k => m i j k s) p.globalRows

theorem debit_eq (b : Fuel.Basis) (V : Shelf.Fences G) (Y : Page G) (m : Quilt.Marks G)
    (dual : Bool) (B : Mat 88 (k+1)) :
    debit b V Y m dual B = Turbo.debit b V Y m dual B := by
  funext s
  simp only [debit,Turbo.debit,Bare.charge_eq,Quick.charge_eq]

def test (p : Fuel.Basis) (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Page G)
    (dual : Bool) (J : Reference) (η : ℚ) (P : Part G k m) :=
  let Y := Mat.read P.Y
  let H := Aggregate.move P.a (Mat.read F.U) (Mat.read F.D) Y
  let B := priceI J (Mat.read H)
  let A := together (debit p V X P.bids dual B)
  let Q := joined Y (Mat.read H) F.b.get A dual C.get (Mat.read B)
  let d := threshold J η k P.a P.d
  shifts.any fun t => Mat.upper Q d (multiplier (P.scalar+t))

theorem test_eq (p : Fuel.Basis) (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m)
    (X : Page G) (dual : Bool) (J : Reference) (η : ℚ) (P : Part G k m) :
    test p V C F X dual J η P = Turbo.test p V C F X dual J η P := by
  simp only [test,debit_eq,Turbo.test]

def chain (p : Fuel.Basis) (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Page G)
    (dual : Bool) (J : Reference) (η : ℚ) :
    ℤ → List (Part G k m) → Bool
  | r, [] => decide (F.bound ≤ r)
  | r, P::ps => decide (P.a-P.d ≤ r) && test p V C F X dual J η P &&
    chain p V C F X dual J η (P.a+P.d) ps

theorem chain_eq (p : Fuel.Basis) (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m)
    (X : Page G) (dual : Bool) (J : Reference) (η : ℚ) (r : ℤ)
    (ps : List (Part G k m)) :
    chain p V C F X dual J η r ps = Turbo.chain p V C F X dual J η r ps := by
  induction ps generalizing r with
  | nil => rfl
  | cons q ps ih => simp only [chain,test_eq,Turbo.chain,ih]

def candidate (p : Fuel.Basis) (V : Fences G) (g : Geometry) (X : Page G) (η : ℚ)
    (P : Whole.Plan G k m) :=
  let F := P.model
  decide (0 < F.bound) && F.okay g && F.radius g &&
    chain p V g.z F X P.dual (Whole.start g F P.dual (lower P.dual P.a P.b)) η 0 P.left &&
    chain p V g.z F X P.dual (Whole.start g F P.dual (upper P.dual P.a P.b)) η 0 P.right

theorem candidate_eq (p : Fuel.Basis) (V : Fences G) (g : Geometry) (X : Page G)
    (η : ℚ) (P : Whole.Plan G k m) :
    candidate p V g X η P = Turbo.candidate p V g X η P := by
  simp only [candidate,chain_eq,Turbo.candidate]

def travel (p : Fuel.Basis) (V : Fences G) (g : Geometry) (X : Page G) (η : ℚ)
    (b : ℕ) : ℕ → List (Stage G) → Bool
  | _,[] => false
  | a,h::t =>
    decide (h.plan.a = a) && candidate p V g X η h.plan &&
      (if t.isEmpty then decide (h.plan.b = b) else travel p V g X η b h.plan.b t)

theorem travel_eq (p : Fuel.Basis) (V : Fences G) (g : Geometry) (X : Page G)
    (η : ℚ) (b a : ℕ) (L : List (Stage G)) :
    travel p V g X η b a L = Turbo.travel p V g X η b a L := by
  induction L generalizing a with
  | nil => rfl
  | cons h t ih => simp only [travel,candidate_eq,Turbo.travel,ih]

def batch (w : Site) (n : ℕ) (G : Layout) (L : List (Request G)) :=
  let X := Docket.board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := Shelf.fences G
  let Y := rows X
  Quilt.ready X && L.all fun r => travel basis V g Y r.margin r.high r.low r.stages

theorem batch_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    {L : List (Request G)} (h : batch w n G L) : complete w L := by
  apply Turbo.batch_ok hw ht hn
  simpa only [batch,travel_eq,Turbo.batch] using h

end Sprint

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
