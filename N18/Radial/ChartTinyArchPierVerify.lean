import N18.Radial.ChartTinyArchPierFast

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Berth
open Arch.Light
open Arch.ShadePay

open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck

def stock (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) :=
  (ts.flatMap fun y => Berth.retainAt d.nodes d.rates d.frame p y.b y.l y.u).map Quick.pack

def tested (s : ℚ) (d : Desk) (ts : List Parcel) (p : Arch.Directed.Pair) (zs : List Clip) :=
  ts.all (guard s d.nodes d.rates d.frame p (Lee.cap d zs))

theorem stock_eq (s : ℚ) (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) :
    Cloud.stock (Pier.rows s d p (Sky.board d.frame ts)) = stock d p ts := by
  simp only [Cloud.stock,Pier.rows,stock,Sky.board,List.flatMap_map,fast_row]
  exact congrArg (fun f => List.map f _) (funext Outline.pack_eq)

theorem tested_eq (s : ℚ) (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) (zs : List Clip) :
    Cloud.tested d (Pier.rows s d p (Sky.board d.frame ts)) zs = tested s d ts p zs := by
  simp only [Cloud.tested,Pier.rows,Sky.board,List.all_map,Function.comp_def,
    Cloud.fixed_eq,fast_row,tested]
  rfl

def pierCheck (κ : ℚ) (x : Wind) (a : Values) (j n : Nat) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Foam.board κ d.nodes x.raw d.kernel).read
  let p := (Shade.prepay x ts).funded (contract H a)
  let bs := stock d p ts
  TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    tested κ d ts p (Incremental.retainedClips d j bs) && Upfront.fastValid H d.t a
      ((Quick.Incremental.retainedClips d j bs).map Quick.Clip.decode) n z b ss

def pierSlow (κ : ℚ) (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Foam.board κ d.nodes x.raw d.kernel).read
  let ps := Shade.panels d.nodes d.frame ts
  let p := (Shade.prepared x.raw ps).funded (contract H a)
  let bs := stock d p ts
  TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    tested κ d ts p (Quick.retainedClips d j bs) && Upfront.valid H d.t a ((Quick.retainedClips d j bs).map Quick.Clip.decode) n z b ss

theorem pierCheck_eq (κ : ℚ) (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    pierCheck κ x a j n z b ss = pierSlow κ x a j n z b ss := by
  simp only [pierCheck,pierSlow,Shade.prepay,Shade.prepare_eq,
    Incremental.retainedClips_eq,
    Upfront.fastValid,Upfront.valid,sail_trim,sail_steps,center_ready]


end Berth
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
