import N18.Radial.ChartTinyArchFineCharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed Quick

def dominant (p q : Arch.Directed.Pair) : Arch.Directed.Pair :=
  ⟨create (fun i => max (TinyNative.Delta.entry p.pos i) (TinyNative.Delta.entry q.pos i)),
   create (fun i => max (TinyNative.Delta.entry p.neg i) (TinyNative.Delta.entry q.neg i))⟩

theorem dominant_eq (p q : Arch.Directed.Pair) (i : Axis) :
    person (dominant p q) i = max (person p i) (person q i) := by
  simp only [person,dominant,vector_create,entry_face,Rat.cast_max]
  split <;> rfl

def lowerHalf (v : Range) := {v with t₂ := (v.t₁+v.t₂)/2}
def upperHalf (v : Range) := {v with t₁ := (v.t₁+v.t₂)/2}

def bestBill (U : Cells) (v : Range) (P : Route) :=
  dominant (finePayAt U v.baseFrame (lowerHalf v).baseFrame P)
    (finePayAt U v.baseFrame (upperHalf v).baseFrame P)

theorem divideAt {T : Tilt} {g a : Base} {q : ℚ} (d : Dilation g T q) (h : a.c = g.c) :
    Dilation a T q := by
  refine ⟨d.one,?_,?_,?_⟩
  · simpa only [Fjord.stretch,basic,h] using d.top
  · simpa only [Fjord.anchor,h] using d.anchor
  · simpa only [basic,h] using d.lower

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem domL (p q : Arch.Directed.Pair) (i : Axis) : person p i ≤ person (dominant p q) i :=
  (le_max_left _ _).trans_eq (dominant_eq p q i).symm

theorem domR (p q : Arch.Directed.Pair) (i : Axis) : person q i ≤ person (dominant p q) i :=
  (le_max_right _ _).trans_eq (dominant_eq p q i).symm

theorem selectHalf {T : Tilt} {g u v : Base} {q : ℚ} (d : Dilation g T q)
    (hu : u.c = g.c) (hv : v.c = g.c) (h : Setup u T ∨ Setup v T)
    (pay : Base → Arch.Directed.Pair) :
    ∃ a, Setup a T ∧ Dilation a T q ∧ ∀ i, person (pay a) i ≤ person (dominant (pay u) (pay v)) i := by
  rcases h with h|h
  · exact ⟨u,h,divideAt d hu,domL (pay u) (pay v)⟩
  exact ⟨v,h,divideAt d hv,domR (pay u) (pay v)⟩

theorem pick_half {T : Tilt} {v : Range} (hc : T.c ∈ Icc (v.c₁:ℝ) v.c₂)
    (ht : T.t ∈ Icc (v.t₁:ℝ) v.t₂) :
    Setup (lowerHalf v).baseFrame T ∨ Setup (upperHalf v).baseFrame T := by
  rcases le_total T.t (((v.t₁+v.t₂)/2:ℚ):ℝ) with h|h
  · exact Or.inl ((lowerHalf v).setup hc ⟨ht.1,h⟩)
  exact Or.inr ((upperHalf v).setup hc ⟨h,ht.2⟩)

end Floe

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
