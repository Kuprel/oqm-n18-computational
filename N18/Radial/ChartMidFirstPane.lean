import N18.Radial.ChartMidFirst
import N18.Radial.ChartMidRange
import N18.Radial.ChartMidIntercept

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

def Rays.summary (U : Rays) (w : Site) (L : Strip) (E : Edges) (k : Choice) :=
  let r := U.levels E (L.branch k)
  leaf w L E k r.low r.high

theorem Rays.summary_ok {U : Rays} {w : Site} {P : Pane} {E : Edges}
    (hw : w.Valid) (ht : w.Tables) (v : U.Valid w) (p : P.Good)
    (h : E.Matches P 13) (f : E.fits 16)
    (L : Strip) (k : Choice) (n : ℕ) : Accurate w L P (U.summary w L E k) n :=
  leaf_ok hw ht p h f (fun _ hr => levels_ok hw ht v p h hr (L.branch k)) n

namespace First

theorem good : pane.Good := by
  have e : Lattice.angle 0 < Lattice.angle 1 := Lattice.incline 0
  rw [Lattice.angle,Lattice.ends.1,Rat.cast_zero,arcsin_zero] at e
  exact ⟨le_rfl,e,arcsin_le_pi_div_two _,le_rfl,
    div_pos pi_pos (by norm_num),by change π/53 ≤ π; linarith only [pi_pos]⟩

theorem inside : pane.within strip := by
  have d : (Lattice.z 1:ℝ) ≤ 1 := by exact_mod_cast (Lattice.breaks 0).2.2
  have e : (0:ℝ) ≤ Lattice.z 1 := by
    exact_mod_cast (Lattice.breaks 0).1.trans (Lattice.breaks 0).2.1.le
  change (Lattice.z 0:ℝ) ≤ sin 0 ∧ sin (arcsin (Lattice.z 1)) ≤ (Lattice.z 1:ℝ)
  rw [Lattice.ends.1,sin_zero,Rat.cast_zero,sin_arcsin (by linarith only [e]) d]
  exact ⟨le_rfl,le_rfl⟩

theorem matched : edges.Matches pane 2 := by
  have q := division_near zero_near (capture_near Fixed.Circle.pi_ok)
    (show 0 < 53 by decide) (show 1 ≤ 53 by decide)
  rw [show division 0 Fixed.Circle.pi57 1 53 = Fixed.Circle.pi57/53 by native_decide,
    show blend ((1:ℕ)/(53:ℕ):ℝ) 0 π = π/53 by norm_num [blend];ring] at q
  have t : (1:ℝ) ≤ 2 := by norm_num
  exact ⟨zero_near.mono t,(capture_near (Lattice.tick_ok 1)).mono t,zero_near.mono t,q⟩

theorem full : edges.Matches pane 13 :=
  ⟨matched.1.mono (by norm_num),matched.2.1.mono (by norm_num),
   matched.2.2.1.mono (by norm_num),matched.2.2.2.mono (by norm_num)⟩

theorem small : edges.fits 16 := by native_decide

def direct (w : Site) : Rays :=
  let l := w.axisWords true
  let r := w.axisWords false
  ⟨(fun a => if a then l else r),beam,
    fun a i => MidCalc.sample (if a then l.data else r.data) (beam i)⟩

theorem direct_ok (w : Site) : (direct w).Valid w :=
  ⟨fun a => by cases a <;> rfl,fun _ _ => rfl,fun a _ _ => by cases a <;> rfl⟩

def range := (direct w).levels edges (strip.branch pick)

theorem interval : range = ⟨127844962011298534,129087659942466320⟩ := by native_decide

theorem tested : Accurate w strip pane ⟨data,range.low,range.high⟩ 0 :=
  Rays.summary_ok valid tables (direct_ok w) good full small strip pick 0

end First

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
