import N18.Radial.ChartFirstInlandTackPrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Tack
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Tiny.Arch.Fleet
open Tiny.Arch.Directed

def check (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :=
  let d := x.desk
  let ts := Quick.precompute d
  let bs := Fjord.board d.frame ts
  let v := contract d.kernel a
  let p := (Fjord.front x bs).funded v
  let vs := Cloud.stock (Fjord.rows 0 d p bs)
  let zs := Mark.retainedClips d j vs
  let ys := Sail.trim (Upfront.late v) (zs.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    TinyNative.Cap.allowed d.nodes L && TinyNative.Cap.allowed d.nodes R &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    vs.all Clip.ok && checkBlocks ys && qs.any (select d.kernel L R d.t a ys n)

def slow (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :=
  let d := x.desk
  let ts := Quick.precompute d
  let v := contract d.kernel a
  let p := (Shade.prepared x.raw (Floe.panels d.nodes d.frame ts)).funded v
  let vs := Floe.stock d p ts
  let zs := Quick.retainedClips d j vs
  let ys := (zs.map Clip.decode).map (Reserve.adjust (Upfront.late v))
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    TinyNative.Cap.allowed d.nodes L && TinyNative.Cap.allowed d.nodes R &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    vs.all Clip.ok && checkBlocks ys && qs.any (select d.kernel L R d.t a ys n)

theorem check_eq (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :
    check x L R a j n qs = slow x L R a j n qs := by
  simp only [check,slow,Floe.front_eq,Floe.stock_eq,Mark.retainedClips_eq,sail_trim]

end Chart.First.Inland.Tack
end
end N18.Interpolation.LabelLaw.Ball
