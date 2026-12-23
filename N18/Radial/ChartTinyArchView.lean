import N18.Radial.ChartTinyArchPanel
import N18.Radial.ChartTinyDeltaFrame

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def directions (B : Panel) : BandData :=
  ⟨Native.kind B.ring.C,B.ring.b,B.ring.pos,TinyNative.Delta.arc B.n B.j⟩

def Setup (g : Base) (T : Tilt) :=
  g.c.interval.Holds T.c ∧ g.t.interval.Holds T.t ∧
    g.ik = (TinyNative.Delta.base g.c g.t).ik ∧ g.h = (TinyNative.Delta.base g.c g.t).h ∧ g.w = (TinyNative.Delta.base g.c g.t).w

def view (g : Base) (B : Panel) (l u : ℚ) :=
  B.window g.c.interval g.t.interval (Cap.envelope l u)

structure Correct (g : Base) (P : Position) (W : Window) : Prop where
  f : P.f.interval = W.r
  z : P.z.interval = W.z
  x : P.num.interval = W.X
  e : P.e.interval = W.E
  y : P.side.interval = W.v
  raw : P.raw.interval = W.Z
  ik : g.ik.interval = W.ik
  dir : g.w.interval = W.w
  c : g.c.interval = W.c
  t : g.t.interval = W.t

theorem shifted (g : Base) (B : Panel) (l u : ℚ) :
    ((directions B).shift l u).interval = (view g B l u).xi := by
  have h (C : Circle) : (Native.kind C).root = C.root := by cases C <;> rfl
  simp [directions,BandData.shift,Cap.FastCheck.bound_eq,Native.coefficient_eq,h,view,Panel.window]

theorem folded (x : Fast.Word) :
    (TinyNative.Delta.fold x).interval =
      if 0 < x.interval.a then Fixed.Interval.one else
        if x.interval.b < 0 then Fixed.Interval.one.opp else Fixed.Interval.one.sym := by
  unfold TinyNative.Delta.fold
  change _ = if 0 < x.a then Fixed.Interval.one else
    if x.b < 0 then Fixed.Interval.one.opp else Fixed.Interval.one.sym
  split_ifs <;> simp

theorem projected {g : Base} {T : Tilt} (h : Setup g T) (B : Panel) (l u : ℚ) :
    Correct g (sweepAt g (directions B) l u) (view g B l u) := by
  let W := view g B l u
  let X := (directions B).shift l u
  let y := (directions B).a.lon
  have hw : g.w.interval = W.w := by
    rw [h.2.2.2.2]
    simp [TinyNative.Delta.base,W,Window.w,Window.u,Window.ik,Window.k,Window.s,view,Panel.window]
  have hh : g.h.interval = W.h := by
    rw [h.2.2.2.1]
    simp [TinyNative.Delta.base,W,Window.h,Window.ik,Window.k,Window.s,view,Panel.window]
  have hk : g.ik.interval = W.ik := by
    rw [h.2.2.1]
    simp [TinyNative.Delta.base,W,Window.ik,Window.k,Window.s,view,Panel.window]
  have hy : y.interval = W.lon := longitude_window
  have hx : X.interval = W.xi := shifted g B l u
  change Correct g (TinyNative.Delta.project g y X) W
  refine ⟨?_,?_,?_,?_,?_,?_,hk,hw,rfl,rfl⟩ <;> simp only [TinyNative.Delta.project,Fast.Word.clamp_ok,Fast.Word.prod_ok,Fast.Word.add_ok,
    Fast.Word.sub_ok,Fast.Word.normal_ok,folded,hx,hy,hh,hw,hk,Window.E,Window.X,Window.Z,
    Window.z,Window.v,Window.r] <;> rfl

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
