import N18.Radial.ChartMidFuelPages

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate
open Chart.Lattice (Layout)
open Shelf (Fences)
namespace Turbo
open Whole Tape
variable {k m : ℕ} {G : Layout}

/-- Nearby dyadic multipliers handle differences in the angular enclosures
of the proposal solver and the exact pricing calculation. -/
def shifts : List ℤ :=
  0 :: ((List.range 16).map (fun i => (2:ℤ)^(i+27))) ++
    ((List.range 27).reverse.map (fun i => (2:ℤ)^i)) ++
    ((List.range 43).reverse.map (fun i => -((2:ℤ)^i)))

def test (b : Fuel.Basis) (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m)
    (X : Page G) (dual : Bool) (J : Reference) (η : ℚ) (P : Part G k m) :=
  let Y := Mat.read P.Y
  let H := Aggregate.move P.a (Mat.read F.U) (Mat.read F.D) Y
  let B := priceI J (Mat.read H)
  let A := together (debit b V X P.bids dual B)
  let Q := joined Y (Mat.read H) F.b.get A dual C.get (Mat.read B)
  let d := threshold J η k P.a P.d
  shifts.any fun t => Mat.upper Q d (multiplier (P.scalar+t))

theorem test_ok (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Page G)
    (dual : Bool) (J : Reference) (η : ℚ) (P : Part G k m)
    (h : test basis V C F X dual J η P) :
    ∃ t, Sweep.test V C F X dual J η {P with scalar := t} := by
  simp only [test,debit_eq,List.any_eq_true] at h
  obtain ⟨t,_,h⟩ := h
  exact ⟨P.scalar+t,h⟩

def chain (b : Fuel.Basis) (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m)
    (X : Page G) (dual : Bool) (J : Reference) (η : ℚ) :
    ℤ → List (Part G k m) → Bool
  | r, [] => decide (F.bound ≤ r)
  | r, P::ps => decide (P.a-P.d ≤ r) && test b V C F X dual J η P &&
    chain b V C F X dual J η (P.a+P.d) ps

theorem chain_ok (V : Fences G) (C : Fast.Cache 88 ℤ) (F : Factor k m) (X : Page G)
    (dual : Bool) (J : Reference) (η : ℚ) (r : ℤ) (ps : List (Part G k m))
    (h : chain basis V C F X dual J η r ps) :
    ∃ qs, Sweep.chain V C F X dual J η r qs := by
  induction ps generalizing r with
  | nil => exact ⟨[],h⟩
  | cons p ps ih =>
    rw [chain,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,ht⟩ := test_ok _ _ _ _ _ _ _ _ h.1.2
    obtain ⟨qs,hq⟩ := ih _ h.2
    refine ⟨{p with scalar := t} :: qs,?_⟩
    rw [Sweep.chain,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨h.1.1,ht⟩,hq⟩

end Turbo

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
