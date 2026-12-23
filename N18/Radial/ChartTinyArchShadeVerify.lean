import N18.Radial.ChartTinyArchShadePrep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Light
open Arch.ShadePay

open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck

def shadeCheck (x : Wind) (a : Values) (j n : Nat) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Lee.board x.raw d.kernel).read
  let p := (Shade.prepay x ts).funded (contract H a)
  let bs := Lumen.stock d p ts
  TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Lee.tested d ts p (Incremental.retainedClips d j bs) && Upfront.fastValid H d.t a
      ((Quick.Incremental.retainedClips d j bs).map Quick.Clip.decode) n z b ss

def shadeSlow (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Lee.board x.raw d.kernel).read
  let ps := Shade.panels d.nodes d.frame ts
  let p := (Shade.prepared x.raw ps).funded (contract H a)
  let bs := slowStock d p ts
  TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Lee.tested d ts p (Quick.retainedClips d j bs) && Upfront.valid H d.t a ((Quick.retainedClips d j bs).map Quick.Clip.decode) n z b ss

theorem shadeCheck_eq (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    shadeCheck x a j n z b ss = shadeSlow x a j n z b ss := by
  simp only [shadeCheck,shadeSlow,Shade.prepay,Shade.prepare_eq,stock_eq,
    Incremental.retainedClips_eq,
    Upfront.fastValid,Upfront.valid,sail_trim,sail_steps,center_ready]


end Light
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
