import N18.Radial.ChartTinyArchVaneMatrix
import N18.Radial.ChartTinyArchVaneFinish

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed
open TinyNative.Delta.Quick Fleet

abbrev Wind := TinyNative.Delta.Directed.Wind
abbrev check := TinyNative.Delta.Directed.check

def slow (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let u := Quick.chargeFor { d with kernel := x.full } ts
  let ps := Vane.panels d.nodes d.frame ts
  let p := (prepare x.raw u ps).active (contract d.kernel a)
  let bs := TinyNative.Delta.Directed.stock d p ts
  TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Midpoint.valid d.kernel d.t a ((Quick.retainedClips d j bs).map Quick.Clip.decode) n z b ss

theorem check_eq (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    check x a j n z b ss = slow x a j n z b ss := by
  simp only [check,TinyNative.Delta.Directed.check,slow,TinyNative.Delta.Directed.prepay,
    prepare,Fees.chargeFor_eq,Incremental.retainedClips_eq,
    Midpoint.Fast.valid,Midpoint.valid,sail_trim,sail_steps,center_ready]

end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
