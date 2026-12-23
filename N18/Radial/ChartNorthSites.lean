import N18.Radial.ChartNorthBox
import N18.Radial.ChartFirstSurface

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Box Fixed Fixed.Series Mesh Chart.Lattice First


def branchAt (F : Formula) (S : Stride) (L : Layout) (u : Chart.Series.Cell)
    (p : L.Sites) (a : Bool) :=
  fun j =>
    let A := Fixed.Series.node L u j p
    lowerWord (F.value A p.1 a) (F.bounded A (S.sizes L p.2.1.1) p.1 a) 0

def boxAt (F : Formula) (S : Stride) (L : Layout) (u : Chart.Series.Cell)
    (p : L.Sites) (a : Bool) := bottom (branchAt F S L u p a)

theorem branchAt_le (F : Formula) (S : Stride) (L : Layout) (u : Chart.Series.Cell)
    (p : L.Sites) (a : Bool) (j : Pair) : boxAt F S L u p a ≤ branchAt F S L u p a j :=
  bottom_le _ _

variable {u : Chart.Series.Cell} {F : Formula} {S : Stride} {q : Ball.Data} {x y : ℝ}
    {d : ℚ} {ps : List Offers.Patch} (L : Layout) (v : L.Cells)

theorem boxAt_ok (f : F.Holds u q d ps) (w : S.Holds u)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    {R : Frame} (h : (L.grid.tile v).owns R) (a : Bool) :
    (L.grid.tile v).value ((Base.plane L (boxAt F S L u) 0 v).v a) R ≤
      (Patchwork.F L u v q d a).val
        (make x y ((L.grid.tile v).α R) ((L.grid.tile v).β R)) := by
  have smooth := (zone L.grid u v).signed_ok q d v.1.1 v.1.2 (Zone.good _ w.hb) a
  let A := fun k => F.bounds S L u v k a
  let B := fun k => F.values L u v k a
  let m := fun k : Pair => boxAt F S L u (L.location v k.1 k.2) a
  have hh (k : Four) : m k.2 ≤ lowerWord (B k) (A k) 0 :=
    by
      have z := branchAt_le F S L u (L.location v k.2.1 k.2.2) a k.1
      simp only [m, A, B, Formula.bounds, Formula.values, Formula.nodes, branchAt,
        Layout.location] at z ⊢
      exact z
  obtain ⟨p,r⟩ := (L.grid.tile v).inside h
  simp only [Mesh.Tile.value,Base.plane]
  exact signed_box (m:=m) (B:=B) (A:=A) smooth (fun k => f.bounds L v w k a)
    (fun k => f.values L v w k a) hh hx hy p r

variable {L} {Y : Profile}

theorem box_lower (hq : Matches q Y) (hd : (d:ℝ) ≠ 0) (f : F.Holds u q d ps)
    (w : S.Holds u) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Base.Lower L (boxAt F S L u) ((u.panel Y d).surface x y) := by
  intro v R h
  obtain ⟨a,b⟩ := (L.grid.tile v).inside h
  have hv := surface_eq L.grid u v hq hd (make_mem hx hy a b)
  change atTile (L.grid.tile v) ((u.panel Y d).surface x y v.1.1 v.1.2)
    ((L.grid.tile v).α R) ((L.grid.tile v).β R) = _ at hv
  rw [atTile,Tile.lat_blend,Tile.lon_blend] at hv
  rw [hv,Jet.demand,add_comm]
  exact add_le_add (max_le_max le_rfl (boxAt_ok L v f w hx hy h true))
    (max_le_max le_rfl (boxAt_ok L v f w hx hy h false))

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
