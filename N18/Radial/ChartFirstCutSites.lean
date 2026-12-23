import N18.Radial.ChartFirstCutSigned

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Slices
open Box Fixed Fixed.Series Mesh Chart.Lattice First Chart.North


def values (piece den : ℕ) (F : Formula) (S : Stride) (L : Layout) (u : Chart.Series.Cell)
    (p : L.Sites) (a : Bool) := Fast.Refine.Cuts.floorAt piece den (branchAt F S L u p a)

variable {piece den : ℕ}
variable {u : Chart.Series.Cell} {F : Formula} {S : Stride} {q : Ball.Data} {x y : ℝ}
    {d : ℚ} {ps : List Offers.Patch} (L : Layout) (v : L.Cells)

theorem values_ok (f : F.Holds u q d ps) (w : S.Holds u)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hn : 0 < den) (part : Within piece den y)
    {R : Frame} (h : (L.grid.tile v).owns R) (a : Bool) :
    (L.grid.tile v).value ((Base.plane L (values piece den F S L u) 0 v).v a) R ≤
      (Patchwork.F L u v q d a).val
        (make x y ((L.grid.tile v).α R) ((L.grid.tile v).β R)) := by
  have smooth := (zone L.grid u v).signed_ok q d v.1.1 v.1.2 (Zone.good _ w.hb) a
  let A := fun k => F.bounds S L u v k a
  let B := fun k => F.values L u v k a
  let m := fun k : Four => branchAt F S L u (L.location v k.2.1 k.2.2) a k.1
  have hh (k : Four) : m k ≤ lowerWord (B k) (A k) 0 := by
    simp only [m,A,B,Formula.bounds,Formula.values,Formula.nodes,branchAt,Layout.location]
    exact le_rfl
  obtain ⟨p,r⟩ := (L.grid.tile v).inside h
  simp only [Mesh.Tile.value,Base.plane]
  exact signed_slice (m:=m) (B:=B) (A:=A) smooth (fun k => f.bounds L v w k a)
    (fun k => f.values L v w k a) hh hx hy hn part p r

variable {L} {Y : Profile}

theorem lower (hq : Matches q Y) (hd : (d:ℝ) ≠ 0) (f : F.Holds u q d ps)
    (w : S.Holds u) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hn : 0 < den) (part : Within piece den y) :
    Base.Lower L (values piece den F S L u) ((u.panel Y d).surface x y) := by
  intro v R h
  obtain ⟨a,b⟩ := (L.grid.tile v).inside h
  have hv := surface_eq L.grid u v hq hd (make_mem hx hy a b)
  change atTile (L.grid.tile v) ((u.panel Y d).surface x y v.1.1 v.1.2)
    ((L.grid.tile v).α R) ((L.grid.tile v).β R) = _ at hv
  rw [atTile,Tile.lat_blend,Tile.lon_blend] at hv
  rw [hv,Jet.demand,add_comm]
  exact add_le_add (max_le_max le_rfl (values_ok L v f w hx hy hn part h true))
    (max_le_max le_rfl (values_ok L v f w hx hy hn part h false))

end Chart.First.Slices
end
end N18.Interpolation.LabelLaw.Ball
