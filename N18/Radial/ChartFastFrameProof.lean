import N18.Radial.ChartCheckedPrefix
import N18.Radial.ChartFastFrame

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


def Band.reset (B : Band) (y p x : Word) : Band := { B with y, p, x }

theorem Band.reset_eq (B : Band) (a : Bool) (y p x : Word) :
    let C := B.reset y p x
    Geometry.mk B.c (B.off a) x B.z B.u B.w.dc (B.drift a)
      (at4 (C.directionsAt (B.speed a))) B.dz (B.du a) (B.cross a)
      (C.live (B.speed a) (B.ddh a) (B.ddu a)) C.ddz (B.ddu a) = C.cached a := by
  dsimp only
  rw [cached_ok,Band.geometry]
  simp only [Band.directionsAt,save4_ok,Band.directions,memo_eq,diagonal]
  have d (f : Matrix) : (fun i j => if i = j then f i i else f i j) = f := by
    funext i j
    split
    · subst j; rfl
    · rfl
  simp only [d]
  rfl

theorem probe_eq (R : Row) (a : Bool) (y : Word) :
    (R.freeze.samples y).get a =
      snapshot (R.L.anchor y) R.W a R.sw.d (R.p.get a) R.r := by
  simp only [Row.freeze,RowFrame.samples,save2_ok,Frame.probe,Row.frame,Frame.refresh,
    precalc_ok,save4_ok,lookup]
  rw [← Band.reset, Band.reset_eq]
  simp only [snapshot,Band.reset,Anchor.band,Anchor.wide,Line.anchor,lookup,Band.off,Anchor.inv,Band.cached]

theorem freeze_eq (R : Row) (y : Word) : R.freeze.actual y = R.actual y := by
  have e : (R.freeze.samples y).get =
      fun a => snapshot (R.L.anchor y) R.W a R.sw.d (R.p.get a) R.r :=
    funext (fun a => probe_eq R a y)
  rw [RowFrame.actual,Row.actual]
  simp only [e,save2_ok]
  rfl

end N18.Radial.Fast
