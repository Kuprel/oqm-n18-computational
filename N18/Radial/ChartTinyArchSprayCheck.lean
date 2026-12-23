import N18.Radial.ChartTinyArchRenew
import N18.Radial.ChartTinyDeltaSpray
import N18.Radial.ChartFirstInlandPassageProof
import N18.Radial.ChartFirstInlandTackPrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace SprayCheck
open Quick Fleet
open First.Inland.Tack (single)

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

structure Plan where
  start : ℚ
  stop : ℚ
  turns : ℕ
  finish : ℕ

def check (v : Plan) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := Surf.precompute d
  let cache := Fjord.board d.frame ts
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (Fjord.front x cache).funded (contract U a)
  let layers := Spray.layers d p cache
  let rs := Spray.view v.start layers
  let bs := Cloud.stock rs
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  let zs := Spray.peel d j bs
  let zz := Spray.peel c v.turns zs
  let es := Spray.peel u v.finish zz
  let ys := Sail.trim (Upfront.late (contract U a)) (es.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Cloud.tested d rs zs &&
    Cloud.tested c (Spray.view v.stop layers) zz &&
    checkBlocks ys && qs.any (single U U d.t a ys n)

def slow (v : Plan) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := Quick.precompute d
  let V := (Shore.board v.start d.nodes x.raw d.kernel).read
  let U := (Shore.board v.stop d.nodes x.raw d.kernel).read
  let p := (Shade.prepared x.raw (Floe.panels d.nodes d.frame ts)).funded (contract U a)
  let bs := Floe.stock d p ts
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  let zs := Quick.retainedClips d j bs
  let zz := Quick.retainedClips c v.turns zs
  let es := Quick.retainedClips u v.finish zz
  let ys := (es.map Clip.decode).map (Reserve.adjust (Upfront.late (contract U a)))
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Floe.tested v.start d ts p zs &&
    Floe.tested v.stop c ts p zz &&
    checkBlocks ys && qs.any (single U U d.t a ys n)

theorem view_eq (s : ℚ) (d : Desk) (p : TinyNative.Delta.Directed.Pair) (ts : List Sky.Tile) :
    Spray.view s (Spray.layers d p ts) = Fjord.rows s d p ts := by
  simp only [Spray.view,Spray.layers,Fjord.rows,List.map_map,Function.comp_def]

theorem guard_eq (s : ℚ) (d : Desk) (p : TinyNative.Delta.Directed.Pair) (ts : List Parcel) (U : Cells)
    (ys : List Clip) :
    Cloud.tested {d with kernel := U} (Fjord.rows s d p (Fjord.board d.frame ts)) ys =
      Floe.tested s {d with kernel := U} ts p ys :=
  Floe.tested_eq s {d with kernel := U} p ts ys

theorem check_eq (v : Plan) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    check v x a j n qs = slow v x a j n qs := by
  simp only [check,slow,Surf.precompute,funext Fleet.surf_strip_eq,Spray.aim,view_eq,
    Floe.front_eq,Floe.stock_eq,Floe.tested_eq,guard_eq,Spray.peel,Passage.retainedClips_eq,sail_trim,Quick.precompute]

end SprayCheck

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
