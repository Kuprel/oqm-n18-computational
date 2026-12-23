import N18.Radial.ChartFirstSigned
import N18.Radial.ChartCurvatureBlocks

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Box Fixed Fixed.Series Mesh Chart.Lattice


def point (polar : Bool) (c t : ℕ) : Chart.Series.Cell :=
  ⟨polar,(c,c),(t,t)⟩

def zero : Stride := ⟨Interval.block 0,Interval.block 0⟩

theorem zero_ok {polar : Bool} {c t : ℕ} (hc : c ≤ 70000) (ht : t ≤ 1000000) :
    zero.Holds (point polar c t) := by
  have h : (Interval.block 0).Holds 0 := by simpa using Interval.block_ok 0
  refine ⟨?_,?_,le_rfl,le_rfl,⟨hc,hc⟩,⟨ht,ht⟩⟩ <;> simpa only [zero,point,sub_self] using h

def atSite (F : Formula) (S : Stride) (L : Layout) (u : Chart.Series.Cell)
    (p : L.Sites) (a : Bool) :=
  let A := Fixed.Series.node L u (false,false) p
  lowerWord (F.value A p.1 a) (F.bounded A (S.sizes L p.2.1.1) p.1 a) 0

variable {u : Chart.Series.Cell} {F : Formula} {S : Stride} {q : Ball.Data}
    {d : ℚ} {ps : List Offers.Patch} (L : Layout) (v : L.Cells)

theorem site_ok (f : F.Holds u q d ps) (w : S.Holds u)
    {R : Frame} (h : (L.grid.tile v).owns R) (a : Bool) :
    (L.grid.tile v).value ((Base.plane L (atSite F S L u) 0 v).v a) R ≤
      (Patchwork.F L u v q d a).val
        (make 0 0 ((L.grid.tile v).α R) ((L.grid.tile v).β R)) := by
  have smooth := (zone L.grid u v).signed_ok q d v.1.1 v.1.2 (Zone.good _ w.hb) a
  let A := fun k => F.bounds S L u v k a
  let B := fun k => F.values L u v k a
  let m := fun k => lowerWord (B k) (A k) 0
  have hc (k) : (A k).Contains (Patchwork.F L u v q d a) := f.bounds L v w k a
  have hb (k) : real ((B k).a - 0) ≤ (Patchwork.F L u v q d a).val (Box.vertex k) := by
    rw [sub_zero]
    exact (f.values L v w k a).1
  obtain ⟨p,r⟩ := (L.grid.tile v).inside h
  exact signed_minorant (B:=B) (loss:=fun _ => 0) (m:=m) smooth hc hb (fun _ => le_rfl) p r

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
