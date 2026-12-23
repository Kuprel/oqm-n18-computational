import N18.Radial.ChartTinyArchTideLift
import N18.Radial.ChartTinyDeltaHavenProof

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

namespace Dock
open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)
def matched (x : TinyNative.Delta.Directed.Wind) (f : Range) (ts : List Sky.Tile) :=
  let d := x.desk
  let F := Punt.family (Outline.family d.nodes)
  let a := (Floe.lowerHalf f).baseFrame
  let b := (Floe.upperHalf f).baseFrame
  let p := ts.flatMap (Barge.loss F a (Fjord.stretch a))
  let q := ts.flatMap (Barge.loss F b (Fjord.stretch b))
  Floe.dominant (Haven.prepare x.raw p) (Haven.prepare x.raw q)

def fast (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let cache := Rise.board fan d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (matched x f cache).funded (contract U a)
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

theorem fast_eq (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range)
    (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    fast fan bundle v f x a j n qs = Rise.fast fan bundle v f x a j n qs := by
  simp only [fast,Rise.fast,matched,TugCheck.prepay,Barge.prepay,Haven.prepare_eq]

variable (fan : Fan) (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def scan (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (bundle : PairedRates.Bundle) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && fast fan bundle ν (C.slab a s.stop) y credit s.steps s.turns qs) &&
      scan b x bundle s.stop ss

def solves (a b : ℚ) (ss : List RunRow) :=
  let x := Rise.proto C
  scan fan C ν credit qs b x (PairedRates.prepare x.desk.rates) a ss

theorem scan_eq (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (bundle : PairedRates.Bundle) (a : ℚ) (ss : List RunRow) :
    scan fan C ν credit qs b x bundle a ss = Rise.fScan fan C ν credit qs b x bundle a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => simp only [scan,Rise.fScan,ih,fast_eq]

def verify (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000) &&
    solves fan (window i j false) ν credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RunRow}
    (h : verify fan ν credit qs i j a b ss = true) : Done a b i j := by
  apply Rise.lift fan ν credit qs
  simpa only [verify,Rise.verify,solves,Rise.fRows,scan_eq] using h

end Dock

end Rise

namespace Tide
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

namespace Dock
open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)
def matched (x : TinyNative.Delta.Directed.Wind) (f : Range) (ts : List Sky.Tile) (L R : Cells) :=
  let d := x.desk
  let F := Punt.family (Outline.family d.nodes)
  let a := (Floe.lowerHalf f).baseFrame
  let b := (Floe.upperHalf f).baseFrame
  let p := ts.flatMap (Barge.loss F a (Fjord.stretch a))
  let q := ts.flatMap (Barge.loss F b (Fjord.stretch b))
  Floe.dominant (Floe.dominant (Haven.prepare L p) (Haven.prepare L q))
    (Floe.dominant (Haven.prepare R p) (Haven.prepare R q))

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

theorem fast_eq (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range)
    (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    fast fan bundle v f x L R a j n qs = Tide.fast fan bundle v f x L R a j n qs := by
  simp only [fast,Tide.fast,matched,Tide.matched,Haven.prepare_eq]

variable (fan : Fan) (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def scan (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && fast fan bundle ν (C.slab a s.stop) y x.left x.right credit s.steps s.turns qs) &&
      scan b x bundle s.stop ss

def solves (a b : ℚ) (ss : List RunRow) :=
  let x := prepare C
  scan fan C ν credit qs b x (PairedRates.prepare x.x.desk.rates) a ss

theorem scan_eq (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) (a : ℚ) (ss : List RunRow) :
    scan fan C ν credit qs b x bundle a ss = Tide.scan fan C ν credit qs b x bundle a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => simp only [scan,Tide.scan,ih,fast_eq]

def verify (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000 ∧ j ≤ 60000) &&
    solves fan (window i j false) ν credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RunRow}
    (h : verify fan ν credit qs i j a b ss = true) : Done a b i j := by
  apply Tide.lift fan ν credit qs
  simpa only [verify,Tide.verify,solves,Tide.solves,scan_eq] using h

end Dock

end Tide

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
