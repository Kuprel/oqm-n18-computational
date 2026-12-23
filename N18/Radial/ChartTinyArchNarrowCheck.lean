import N18.Radial.ChartTinyArchNarrow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Tide.Narrow
open Quick Fleet
open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)
set_option maxHeartbeats 950000

def fast (fan : Fan) (h : Arcs) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let cache := board fan h d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (Dock.matched x f cache L R).funded (contract U a)
  let layers := Loft.layers bundle d p cache
  let rs := Spray.view v.start layers
  let bs := Cloud.stock rs
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  let zs := (Scout.scout d j bs 13 10000).stock
  let zz := (Scout.scout c v.turns zs 13 20000).stock
  let es := (Scout.scout u v.finish zz 13 150000).stock
  let ys := Sail.trim (Upfront.late (contract U a)) (es.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Cloud.tested d rs zs &&
    Cloud.tested c (Spray.view v.stop layers) zz &&
    checkBlocks ys && qs.any (GustCheck.single U U d.t a ys n)

variable (fan : Fan) (C : Belt) (tiers : ℚ → List Mainsail.Test)

def run (h : Arcs) (v : Range) (x : Ready) (bundle : PairedRates.Bundle) (s : Mainsail.Test) :=
  let y := x.x.withRow v.baseFrame (corridors s.path)
  usable s.path && fast fan h bundle s.plan v y x.left x.right s.credit s.steps s.turns s.profiles

def scan (h : Arcs) (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) : ℚ → List ℚ → Bool
  | a,[] => decide (b ≤ a)
  | a,c::cs =>
    (tiers c).any (run fan h (C.slab a c) x bundle) && scan h b x bundle c cs

def solves (a b : ℚ) (ss : List ℚ) :=
  let x := prepare C
  scan fan C tiers (build fan) b x (PairedRates.prepare x.x.desk.rates) a ss

def verify (i j a b : ℕ) (ss : List ℚ) :=
  decide (b ≤ 990000 ∧ j ≤ 60000) &&
    solves fan (window i j false) tiers (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem run_eq (v : Range) (x : Ready) (bundle : PairedRates.Bundle) :
    run fan (build fan) v x bundle = Mainsail.run fan v x bundle := by
  funext s
  simp only [run,Mainsail.run,fast,Skiff.fast,board_eq]

theorem scan_eq (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) (a : ℚ) (ss : List ℚ) :
    scan fan C tiers (build fan) b x bundle a ss = Mainsail.scan fan C tiers b x bundle a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons c cs ih => simp only [scan,Mainsail.scan,run_eq,ih]

theorem lift {i j a b : ℕ} {ss : List ℚ}
    (h : verify fan tiers i j a b ss = true) : Done a b i j := by
  refine Mainsail.lift fan tiers (ss := ss) ?_
  simpa only [verify,Mainsail.verify,solves,Mainsail.solves,scan_eq] using h

end Tide.Narrow

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
