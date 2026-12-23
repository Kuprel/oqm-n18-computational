import N18.Radial.ChartFirstInlandYardProof
import N18.Radial.ChartTinyArchRibbonRows
import N18.Radial.ChartTinyDeltaTug
import N18.Radial.ChartTinyDeltaBargeProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace TugCheck
open Quick Fleet Ribbon
open First.Inland.Arch (window)
open Latitude.Dawn (Done)

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem layers_eq (r : PairedRates.Bundle) (d : Desk) (p : TinyNative.Delta.Directed.Pair) (ts : List Sky.Tile) :
    Tug.layers r d p ts = Gust.layers r d p ts := by
  simp only [Tug.layers,Gust.layers,Yard.retain_eq]

def prepay (x : TinyNative.Delta.Directed.Wind) (f : Range) (ts : List Sky.Tile) :=
  Floe.dominant (Barge.prepay x.desk.nodes x.raw (Floe.lowerHalf f).baseFrame ts)
    (Barge.prepay x.desk.nodes x.raw (Floe.upperHalf f).baseFrame ts)

theorem prepay_eq (x : TinyNative.Delta.Directed.Wind) (f : Range) (ts : List Sky.Tile) :
    prepay x f ts = Floe.atBest x f ts := by
  simp only [prepay,Floe.atBest,Barge.prepay_eq]

def active (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let cache := board fan d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (prepay x f cache).funded (contract U a)
  let layers := Tug.layers bundle d p cache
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


theorem active_eq (fan : Fan) (r : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range)
    (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    active fan r v f x a j n qs = Ribbon.fast fan r v f x a j n qs := by
  simp only [active,Ribbon.fast,prepay_eq,layers_eq]

variable (fan : Fan) (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def tally (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (bundle : PairedRates.Bundle) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && active fan bundle ν (C.slab a s.stop) y credit s.steps s.turns qs) &&
      tally b x bundle s.stop ss

theorem tally_eq (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (bundle : PairedRates.Bundle) (a : ℚ) (ss : List RunRow) :
    tally fan C ν credit qs b x bundle a ss = Ribbon.fScan fan C ν credit qs b x bundle a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => simp only [tally,Ribbon.fScan,ih,active_eq]

def run (a b : ℚ) (ss : List RunRow) :=
  let x := proto C
  tally fan C ν credit qs b x (PairedRates.prepare x.desk.rates) a ss

def verify (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000) &&
    run fan (window i j false) ν credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RunRow}
    (h : verify fan ν credit qs i j a b ss = true) : Done a b i j := by
  apply Ribbon.lift fan ν credit qs
  simpa only [verify,Ribbon.verify,run,Ribbon.fRows,tally_eq] using h

end TugCheck

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
