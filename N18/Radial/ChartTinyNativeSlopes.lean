import N18.Radial.ChartTinyNativeSchedule

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole.Native

def encodeSlopes (S : Slopes) : TinyNative.Slopes :=
  ⟨Fast.encodeTable S.base,Fast.encodeTable S.lat,Fast.encodeTable S.axis⟩

def evaluate (C : Circle) (p : Ball.Data) : TinyNative.Slopes :=
  if C.straight then
    ⟨Fast.makeTable (C.quotient p.R),Fast.makeTable (C.quotient p.V),
      Fast.makeTable (Power.sub p.V (C.quotient p.U))⟩
  else
    ⟨Fast.makeTable (C.quotient p.K), Fast.makeTable (C.quotient p.L),Fast.makeTable []⟩

theorem evaluate_eq (C : Circle) (p : Ball.Data) :
    evaluate C p = encodeSlopes (Slopes.pack C p) := by
  unfold evaluate Slopes.pack
  split <;> simp only [encodeSlopes,Fast.makeTable_ok]

def book (p : Ball.Data) : TinyNative.Book :=
  ⟨evaluate .axis p,evaluate .zero p,evaluate .half p,evaluate .outer p⟩

theorem book_eq (p : Ball.Data) (C : Circle) :
    (book p).pick (kind C) = encodeSlopes (store p C) := by
  rw [store_eq,← evaluate_eq]
  cases C <;> rfl

theorem coefficient_eq (x : ℚ) :
    (TinyNative.encode x).interval = Fixed.Series.coefficient x := by
  rw [TinyNative.encode,Fast.Word.pack_ok]
  rfl

theorem read_eq (S : Slopes) (C : Circle) (Z E : Fast.Word) :
    ((encodeSlopes S).read (kind C) Z E).interval =
      S.read C Z.interval Z.interval E.interval E.interval := by
  cases C <;>
    simp [encodeSlopes,TinyNative.Slopes.read,Slopes.read,kind,
      TinyNative.Kind.straight,Circle.straight]

theorem floor_eq (step : ℚ) (S : Slopes) (Z : Zone) :
    (span Z).floor step (encodeSlopes S) = Z.floor step S := by
  rw [TinyNative.Band.floor,choice_eq]
  simp only [span,Zone.floor,Zone.span,bitSign_eq,Fast.Word.a_ok,Fast.Word.prod_ok,
    read_eq,Fast.Word.hull_ok,coefficient_eq]
  rfl

theorem basis_eq (s b : Bool) (z : ℚ) :
    (TinyNative.basis table s b z).val = height s b z := by
  rw [TinyNative.basis,stash_eq]
  rfl

theorem create_eq (step : ℚ) (p : Ball.Data) (Z : Zone) :
    (span Z).create table step (book p) = tile (Z.edge step (store p)) := by
  rw [TinyNative.Band.create,show (span Z).k = kind Z.C from rfl,book_eq,
    floor_eq,radius_eq,radius_eq,basis_eq,basis_eq,straight_eq]
  simp only [tile,Zone.edge,Pole.cache_eq]
  rfl

def check (p : Ball.Data) (step : ℚ) (b : Bool) (ps : List Patch) (L : Run) :=
  TinyNative.certify table (L.zones.map span) (book p) step
    (ps.map (entry b)) tariff L.prices L.rounds

theorem check_eq_certify (p : Ball.Data) (step : ℚ) (b : Bool) (ps : List Patch) (L : Run) :
    check p step b ps L = certify p step (kernel b ps) L := by
  rw [check,TinyNative.certify,stash_eq,stash_eq,stash_eq,complete_eq,← patches,
    matrix_eq,certify]
  have he : ((L.zones.map span).map fun Z => Z.create table step (book p)) =
      (series p step L.zones).map tile := by
    simp only [series,List.map_map,Function.comp_def,create_eq]
  rw [he,test_eq]

end Pole.Native

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
