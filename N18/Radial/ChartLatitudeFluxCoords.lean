import N18.Radial.ChartLatitudeArcPath
import N18.Radial.ChartLatitudeFluxNative
import N18.Radial.ChartTinyFocusRectangle
import N18.Radial.ChartTinyFocusBill

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 8192

namespace Tile
variable (z : Tile)

def pos := if z.j then z.C.direction z.g else !(z.C.direction z.g)
def face : Stream.Face := ⟨Pole.Native.kind z.C,z.g,z.j,z.pos⟩

theorem faces : Tile.all.map Tile.face = Stream.faces := rfl

theorem positive_dir : sign z.pos = z.dir := by
  rw [pos,dir,← Circle.direction_eq]
  cases z.j <;> cases z.C.direction z.g <;> norm_num [sign]

def panel (s : Stream.Slice) (i : ℕ) : Panel := ⟨⟨z.C,z.g,z.pos⟩,s.n,i⟩

def bin (s : Stream.Slice) (i : ℕ) (D : Rotation) (u : ℝ) :=
  {x ∈ z.region D (s.δ*u) u | (rect D x.1.1).2 ∈
    Icc (Dyadic.grid s.n i) (Dyadic.grid s.n (i+1))}

theorem cover {s : Stream.Slice} {D : Rotation} {u : ℝ} {x : Table}
    (h : x ∈ z.region D (s.δ*u) u) :
    ∃ i ∈ List.range (2^s.n), x ∈ z.bin s i D u := by
  obtain ⟨i,hi,hθ⟩ := Dyadic.index s.n (rect_range D x.1.1).2
  exact ⟨i,List.mem_range.mpr hi,h,hθ⟩

theorem coords {D : Rotation} {s : Stream.Slice} {u : ℝ} {i : ℕ} {x : Table}
    (hh : s.h.interval.Holds D.h) (hw : s.w.interval.Holds D.w) (he : D.ε = 1)
    (hu : 0 ≤ u) (hm : u ≤ s.δ) (hs : (s.δ:ℝ) ≤ 1/10)
    (hi : i < 2^s.n) (hx : x ∈ z.bin s i D u) :
    Captured D x.1.1 (z.face.position s i) := by
  refine capture_ok hh hw ?_ ?_ ?_ ?_
  · rw [Fast.Word.one_ok,he]
    exact Fixed.Interval.one_ok
  · have hy : (Cap.envelope 0 (2*s.δ)).Holds (z.y D x.1.1) := by
      apply Cap.envelope_ok
      rw [Rat.cast_zero,Rat.cast_mul,Rat.cast_ofNat]
      have g := hx.1.2.2.2.1
      exact ⟨g.1,by linarith only [g.2,hm,hu,mul_le_mul_of_nonneg_right hs hu]⟩
    have hr := (Series.coefficient_ok z.C.root).add (hy.flip z.pos)
    rw [positive_dir,y,← mul_assoc,← sq,dir_sq,one_mul,add_sub_cancel] at hr
    simp only [Stream.Face.proj,Stream.Face.band,BandData.shift,face,
      Fast.Word.clamp_ok,Fast.Word.add_ok,Fast.Word.flip_ok,Pole.Native.root_eq,
      Pole.Native.coefficient_eq,Cap.FastCheck.bound_eq]
    exact hr.clamp (rect_range D x.1.1).1
  · rw [Stream.Face.band,Arch.longitude_window]
    exact Dyadic.band_ok (Nat.le_succ i) hi hx.2
  · intro b hb
    cases Option.some.inj hb
    exact hx.1.2.2.1

end Tile

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
