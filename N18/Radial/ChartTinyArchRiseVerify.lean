import N18.Radial.ChartTinyArchRiseViews

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Ribbon (Fan tiles)
open First.Inland.Tack (single)

def fast (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let cache := board fan d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (TugCheck.prepay x f cache).funded (contract U a)
  let layers := Loft.layers bundle d p cache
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
    checkBlocks ys && qs.any (GustCheck.single U U d.t a ys n)


def check (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind)
    (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  fast fan (PairedRates.prepare x.desk.rates) v f x a j n qs

theorem fast_eq (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind)
    (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    fast fan (PairedRates.prepare x.desk.rates) v f x a j n qs = check fan v f x a j n qs := rfl

def slow (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := d.lanes.flatMap (tiles fan)
  let V := (Shore.board v.start d.nodes x.raw d.kernel).read
  let U := (Shore.board v.stop d.nodes x.raw d.kernel).read
  let p := (Floe.dominant (Shade.prepared x.raw (Floe.finePanels d.nodes d.frame (Floe.lowerHalf f).baseFrame ts))
    (Shade.prepared x.raw (Floe.finePanels d.nodes d.frame (Floe.upperHalf f).baseFrame ts))).funded (contract U a)
  let bs := Rise.stock d p ts
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  let zs := Quick.retainedClips d j bs
  let zz := Quick.retainedClips c v.turns zs
  let es := Quick.retainedClips u v.finish zz
  let ys := (es.map Clip.decode).map (Reserve.adjust (Upfront.late (contract U a)))
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Rise.tested v.start d ts p zs &&
    Rise.tested v.stop c ts p zz &&
    checkBlocks ys && qs.any (single U U d.t a ys n)



theorem check_eq (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    check fan v f x a j n qs = slow fan v f x a j n qs := by
  simp only [check,fast,slow,Spray.aim,Rise.view_eq,Rise.prepay_eq,Floe.atBest_eq,
    Rise.stock_eq,Rise.tested_eq,Rise.guard_eq,Spray.peel,Passage.retainedClips_eq,sail_trim,GustCheck.single_func]

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
