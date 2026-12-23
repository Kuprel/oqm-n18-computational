import N18.Radial.ChartFastBand
import N18.Radial.ChartFastAnchorProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


@[simp] theorem memo_eq {A : Type} (f : Pair → A) : memo f = f := by
  funext ⟨i,j⟩
  cases i <;> cases j <;> rfl

@[simp] theorem diag_eq (f : Matrix) : diagonal f = f := by
  funext i j
  simp only [diagonal,memo_eq]
  split
  · subst j
    rfl
  · rfl

namespace Band
variable (B : Band) (a : Bool) (i j : Pair)

@[simp] theorem read_c : B.c.interval = B.see.c := rfl
@[simp] theorem read_t : B.t.interval = B.see.t := rfl
@[simp] theorem read_z : B.z.interval = B.see.z := rfl
@[simp] theorem read_l : B.l.interval = B.see.l := rfl
@[simp] theorem read_y : B.y.interval = B.see.y := rfl
@[simp] theorem read_r : B.r.interval = B.see.r := rfl
@[simp] theorem read_p : B.p.interval = B.see.p := rfl
@[simp] theorem read_g : B.g.interval = B.see.g := rfl
@[simp] theorem read_ig : B.ig.interval = B.see.ig := rfl
@[simp] theorem read_inv : B.inv.interval = B.see.inv := rfl
@[simp] theorem read_u : B.u.interval = B.see.u := rfl
@[simp] theorem read_H : B.H.interval = B.see.H := rfl
@[simp] theorem read_x : B.x.interval = B.see.x := rfl
@[simp] theorem read_w : B.w.see = B.see.w := rfl

@[simp] theorem dt_ok : (B.dt i).interval = B.see.dt i := by
  simp [Band.dt, Series.Band.dt]

@[simp] theorem dr_ok : (B.dr i).interval = B.see.dr i := by
  simp [Band.dr, Series.Band.dr]

@[simp] theorem dz_ok : (B.dz i).interval = B.see.dz i := by
  simp [Band.dz, Series.Band.dz]

@[simp] theorem ddt_ok : (B.ddt i j).interval = B.see.ddt i j := by
  simp [Band.ddt, Series.Band.ddt]

@[simp] theorem ddr_ok : (B.ddr i j).interval = B.see.ddr i j := by
  simp [Band.ddr, Series.Band.ddr]

@[simp] theorem ddz_ok : (B.ddz i j).interval = B.see.ddz i j := by
  simp [Band.ddz, Series.Band.ddz]

@[simp] theorem dg_ok : (B.dg i).interval = B.see.dg i := by
  simp [Band.dg, Series.Band.dg]

@[simp] theorem ddg_ok : (B.ddg i j).interval = B.see.ddg i j := by
  simp [Band.ddg, Series.Band.ddg]

@[simp] theorem off_ok : (B.off a).interval = B.see.off a := by
  simp [Band.off, Series.Band.off]

@[simp] theorem drift_ok : (B.drift a i).interval = B.see.drift a i := by
  simp [Band.drift, Series.Band.drift]

@[simp] theorem den_ok : (B.den a i).interval = B.see.den a i := by
  simp [Band.den, Series.Band.den]

@[simp] theorem cross_ok : (B.cross a i j).interval = B.see.cross a i j := by
  simp [Band.cross, Series.Band.cross]

@[simp] theorem speed_ok : (B.speed a i).interval = B.see.speed a i := by
  simp [Band.speed, Series.Band.speed]

@[simp] theorem du_ok : (B.du a i).interval = B.see.du a i := by
  simp [Band.du, Series.Band.du]

@[simp] theorem dh_ok : (B.dh a i).interval = B.see.dh a i := by
  simp [Band.dh, Series.Band.dh]

@[simp] theorem climb_ok : (B.climb).interval = B.see.climb := by
  simp [Band.climb, Series.Band.climb]

@[simp] theorem turn_ok : (B.turn).interval = B.see.turn := by
  simp [Band.turn, Series.Band.turn]

@[simp] theorem spin_ok : (B.spin).interval = B.see.spin := by
  simp [Band.spin, Series.Band.spin]

@[simp] theorem dx_ok : (B.dx a i).interval = B.see.dx a i := by
  simp [Band.dx, Series.Band.dx]

@[simp] theorem bend_ok : (B.bend a i j).interval = B.see.bend a i j := by
  simp [Band.bend, Series.Band.bend]

@[simp] theorem ddu_ok : (B.ddu a i j).interval = B.see.ddu a i j := by
  simp [Band.ddu, Series.Band.ddu, Band.curve, Series.Band.curve]

@[simp] theorem ddh_ok : (B.ddh a i j).interval = B.see.ddh a i j := by
  simp [Band.ddh, Series.Band.ddh, Band.curve, Series.Band.curve]

@[simp] theorem spatial_ok : (B.spatial i j).interval = B.see.spatial i j := by
  simp [Band.spatial, Series.Band.spatial]

@[simp] theorem middle_ok : (B.middle i).interval = B.see.middle i := by
  simp [Band.middle, Series.Band.middle]

@[simp] theorem axial_ok : (B.axial a i j).interval = B.see.axial a i j := by
  simp [Band.axial, Series.Band.axial]

@[simp] theorem ddx_ok : (B.ddx a i j).interval = B.see.ddx a i j := by
  simp [Band.ddx, Series.Band.ddx]

@[simp] theorem directions_eq : B.directions a = B.dx a := by
  rw [directions,memo_eq]
  rfl

end Band

def Geometry.see (G : Geometry) : Series.Geometry :=
  ⟨G.c.interval,G.w.interval,G.x.interval,G.z.interval,G.u.interval,
   fun i => (G.dc i).interval,fun i => (G.dw i).interval,fun i => (G.dx i).interval,
   fun i => (G.dz i).interval,fun i => (G.du i).interval,fun i j => (G.ddw i j).interval,
   fun i j => (G.ddx i j).interval,fun i j => (G.ddz i j).interval,fun i j => (G.ddu i j).interval⟩

@[simp] theorem geometry_ok (B : Band) (a : Bool) :
    (B.geometry a).see = B.see.geometry a := by
  simp [Geometry.see,Band.geometry,Series.Band.geometry]

end N18.Radial.Fast
