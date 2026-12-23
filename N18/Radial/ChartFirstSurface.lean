import N18.Radial.ChartFirstVertex

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Box Fixed Fixed.Series Mesh Chart.Lattice


variable {L : Layout} {u : Chart.Series.Cell} {F : Formula} {S : Stride} {q : Ball.Data}
    {d : ℚ} {ps : List Offers.Patch} {Y : Profile}

theorem lower_at (hq : Matches q Y) (hd : (d:ℝ) ≠ 0) (f : F.Holds u q d ps)
    (w : S.Holds u) :
    Base.Lower L (atSite F S L u) ((u.panel Y d).surface 0 0) := by
  intro v R h
  obtain ⟨a,b⟩ := (L.grid.tile v).inside h
  have hv := surface_eq L.grid u v hq hd
    (make_mem (x:=0) (y:=0) (by norm_num) (by norm_num) a b)
  change atTile (L.grid.tile v) ((u.panel Y d).surface 0 0 v.1.1 v.1.2)
    ((L.grid.tile v).α R) ((L.grid.tile v).β R) = _ at hv
  rw [atTile,Tile.lat_blend,Tile.lon_blend] at hv
  rw [hv,Jet.demand,add_comm]
  exact add_le_add (max_le_max le_rfl (site_ok L v f w h true))
    (max_le_max le_rfl (site_ok L v f w h false))

variable {c t : ℕ} {p : Bool}

theorem tilt_mem (ht : t ≤ 1000000) : rad t ∈ Icc (0:ℝ) 1 := by
  have h : (t:ℝ) ≤ 1000000 := by exact_mod_cast ht
  unfold rad
  constructor
  · positivity
  · linarith only [h]

theorem at_point (ht : t ≤ 1000000) :
    ((point p c t).panel Y d).surface 0 0 =
      Middle.atTilt (Curvature.startProfile p) Y d (rad c) (rad t) := by
  have h := tilt_mem ht
  have h' : -1 ≤ rad t := by linarith only [h.1]
  funext s b α φ
  simp only [Chart.Series.Cell.panel,Chart.Series.Cell.C,Chart.Series.Cell.θ,point,
    blend_repeat,Chart.Series.angle,Real.sin_arcsin h' h.2]
  rfl

theorem at_point_ok (hq : Matches q Y) (hd : (d:ℝ) ≠ 0)
    (f : F.Holds (point p c t) q d ps)
    (hc : c ≤ 70000) (ht : t ≤ 1000000) :
    Base.Lower L (atSite F zero L (point p c t))
      (Middle.atTilt (Curvature.startProfile p) Y d (rad c) (rad t)) := by
  rw [← at_point ht]
  exact lower_at hq hd f (zero_ok hc ht)

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
