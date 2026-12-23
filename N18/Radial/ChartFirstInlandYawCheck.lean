import N18.Radial.ChartFirstInlandQuayBatch
import N18.Radial.ChartFirstInlandTackBatch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Yaw
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Tiny.Arch.Fleet
open Tiny.Arch.Directed
open Tack (Choice)

def check (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :=
  let d := x.desk
  let ts := Quick.precompute d
  let bs := Sky.board d.frame ts
  let v := contract d.kernel a
  let p := (Port.front x bs).funded v
  let vs := Cloud.stock (Jet.rows 0 d p bs)
  let zs := Passage.retainedClips d j vs
  let ys := Sail.trim (Upfront.late v) (zs.map Clip.decode)
  TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    TinyNative.Cap.allowed d.nodes L && TinyNative.Cap.allowed d.nodes R &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    vs.all Clip.ok && checkBlocks ys && qs.any (QuayBatch.select d.kernel L R d.t a ys n)

def slow (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :=
  let d := x.desk
  let ts := Quick.precompute d
  let v := contract d.kernel a
  let p := (Shade.prepared x.raw (Shade.panels d.nodes d.frame ts)).funded v
  let vs := Berth.stock d p ts
  let zs := Quick.retainedClips d j vs
  let ys := (zs.map Clip.decode).map (Reserve.adjust (Upfront.late v))
  TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    TinyNative.Cap.allowed d.nodes L && TinyNative.Cap.allowed d.nodes R &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    vs.all Clip.ok && checkBlocks ys && qs.any (Tack.select d.kernel L R d.t a ys n)

theorem check_eq (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :
    check x L R a j n qs = slow x L R a j n qs := by
  simp only [check,slow,ShoreCheck.rows_eq,Port.front_eq,Sky.prepare_eq,Berth.stock_eq,
    Passage.retainedClips_eq,Shade.prepay,Shade.prepare_eq,sail_trim,QuayBatch.select_eq]

end Chart.First.Inland.Yaw
end
end N18.Interpolation.LabelLaw.Ball
