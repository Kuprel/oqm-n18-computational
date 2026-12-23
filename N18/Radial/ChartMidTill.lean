import N18.Radial.ChartMidTableau

namespace N18.Radial.Fast.Refine.Latitude.Till

open PriceRows (Block)
open Porch (Saved)

/-- Keep the original indices. A valid pair of packed rows determines
both six-entry weight functions even after a midpoint step. -/
def weight (w : Weights) (a b : Block) : Weights :=
  if a.valid && b.valid then
    { w with low := Timber.unpack a, high := Timber.unpack b }
  else w

def Good (w : Weights) (a b : Block) :=
  a = PriceRows.row (weight w a b).low ∧ b = PriceRows.row (weight w a b).high

theorem good (p : Saved) : Good p.point.data p.a p.b := by
  unfold Good weight
  split
  · next h =>
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp h
    exact ⟨(Timber.roundtrip (Timber.bounded_row p.ha h₁) h₁).symm,
      (Timber.roundtrip (Timber.bounded_row p.hb h₂) h₂).symm⟩
  · exact ⟨p.ha,p.hb⟩

structure Corner where
  w : Weights
  a : Block
  b : Block
  t : Int
  f : Int
  fee : Int
  ok : Good w a b

def Corner.view (p : Corner) : Saved :=
  ⟨⟨weight p.w p.a p.b,⟨p.t,p.f⟩,p.fee⟩,p.a,p.b,p.ok.1,p.ok.2⟩

def put (p : @& Saved) (s : Two Int) : Corner :=
  ⟨p.point.data,p.a,p.b,s.t,s.f,p.point.fee,good p⟩

def lift (p : Saved) := put p p.point.signed

theorem avg_good (x y : Corner)
    (h : x.a.valid = true ∧ y.a.valid = true ∧ x.b.valid = true ∧ y.b.valid = true) :
    Good x.w (Timber.average x.a y.a) (Timber.average x.b y.b) := by
  unfold Good weight
  exact ⟨(Timber.roundtrip (Timber.bounded_avg (Timber.bounded_row x.ok.1 h.1)
          (Timber.bounded_row y.ok.1 h.2.1)) rfl).symm,
         (Timber.roundtrip (Timber.bounded_avg (Timber.bounded_row x.ok.2 h.2.2.1)
          (Timber.bounded_row y.ok.2 h.2.2.2)) rfl).symm⟩

def middle (x y : @& Corner) : Corner :=
  if h : x.a.valid = true ∧ y.a.valid = true ∧ x.b.valid = true ∧ y.b.valid = true then
    ⟨x.w,Timber.average x.a y.a,Timber.average x.b y.b,
      (x.t+y.t)/2,(x.f+y.f)/2,Spot.mean x.fee y.fee,avg_good x y h⟩
  else lift (Plain.middle x.view y.view)

end N18.Radial.Fast.Refine.Latitude.Till
