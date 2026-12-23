import N18.Radial.ChartTinyArchRiseRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Tide
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

open Ribbon (Fan tiles)
open First.Inland.Tack (single)

def matched (x : TinyNative.Delta.Directed.Wind) (f : Range) (ts : List Sky.Tile) (L R : Cells) :=
  let d := x.desk
  let F := Punt.family (Outline.family d.nodes)
  let a := (Floe.lowerHalf f).baseFrame
  let b := (Floe.upperHalf f).baseFrame
  let p := ts.flatMap (Barge.loss F a (Fjord.stretch a))
  let q := ts.flatMap (Barge.loss F b (Fjord.stretch b))
  Floe.dominant (Floe.dominant (Moor.prepare L p) (Moor.prepare L q))
    (Floe.dominant (Moor.prepare R p) (Moor.prepare R q))

def charge (d : Desk) (f : Range) (ts : List Parcel) (L : Cells) :=
  Floe.dominant (Shade.prepared L (Floe.finePanels d.nodes d.frame (Floe.lowerHalf f).baseFrame ts))
    (Shade.prepared L (Floe.finePanels d.nodes d.frame (Floe.upperHalf f).baseFrame ts))

theorem matched_eq (x : TinyNative.Delta.Directed.Wind) (f : Range) (fan : Fan) (L R : Cells) :
    matched x f (Rise.board fan x.desk) L R =
    Floe.dominant (charge x.desk f (x.desk.lanes.flatMap (tiles fan)) L)
      (charge x.desk f (x.desk.lanes.flatMap (tiles fan)) R) := by
  have h (H : Cells) :
      TugCheck.prepay {x with raw := H} f (Rise.board fan x.desk) =
      charge x.desk f (x.desk.lanes.flatMap (tiles fan)) H := by
    exact (Rise.prepay_eq {x with raw := H} f fan).trans (Floe.atBest_eq _ _ _)
  exact congrArg₂ Floe.dominant (h L) (h R)

def fast (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let cache := Rise.board fan d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (matched x f cache L R).funded (contract U a)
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


def check (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (L R : Cells)
    (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  fast fan (PairedRates.prepare x.desk.rates) v f x L R a j n qs

theorem fast_eq (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (L R : Cells)
    (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    fast fan (PairedRates.prepare x.desk.rates) v f x L R a j n qs = check fan v f x L R a j n qs := rfl

def slow (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := d.lanes.flatMap (tiles fan)
  let V := (Shore.board v.start d.nodes x.raw d.kernel).read
  let U := (Shore.board v.stop d.nodes x.raw d.kernel).read
  let p := (Floe.dominant (charge d f ts L) (charge d f ts R)).funded (contract U a)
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



theorem check_eq (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    check fan v f x L R a j n qs = slow fan v f x L R a j n qs := by
  simp only [check,fast,slow,Spray.aim,Rise.view_eq,matched_eq,
    Rise.stock_eq,Rise.tested_eq,Rise.guard_eq,Spray.peel,Passage.retainedClips_eq,sail_trim,GustCheck.single_func]

end Tide

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
