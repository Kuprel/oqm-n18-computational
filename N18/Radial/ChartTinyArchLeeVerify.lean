import N18.Radial.ChartTinyArchLeeStock

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Light
open Arch.Glow

open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck

def leeCheck (x : Wind) (a : Values) (j n : Nat) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Lee.board x.raw d.kernel).read
  let p := (Glint.prepay x ts).funded (contract H a)
  let bs := Lumen.stock d p ts
  TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Lee.tested d ts p (Incremental.retainedClips d j bs) && Upfront.fastValid H d.t a
      ((Quick.Incremental.retainedClips d j bs).map Quick.Clip.decode) n z b ss

def leeSlow (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Lee.board x.raw d.kernel).read
  let u := Quick.chargeFor { d with kernel := x.full } ts
  let ps := Glint.panels d.nodes d.frame ts
  let p := (Arch.Directed.prepare x.raw u ps).funded (contract H a)
  let bs := slowStock d p ts
  TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Lee.tested d ts p (Quick.retainedClips d j bs) && Upfront.valid H d.t a ((Quick.retainedClips d j bs).map Quick.Clip.decode) n z b ss

theorem leeCheck_eq (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    leeCheck x a j n z b ss = leeSlow x a j n z b ss := by
  simp only [leeCheck,leeSlow,Glint.prepay,Current.prepare_eq,stock_eq,
    Arch.Directed.prepare,Fees.chargeFor_eq,Incremental.retainedClips_eq,
    Upfront.fastValid,Upfront.valid,sail_trim,sail_steps,center_ready]


end Light
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
