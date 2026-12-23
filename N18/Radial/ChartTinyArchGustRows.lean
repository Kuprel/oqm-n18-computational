import N18.Radial.ChartTinyArchFineRows
import N18.Radial.ChartTinyDeltaGust
import N18.Radial.ChartFirstInlandMastProof
import N18.Radial.ChartFirstInlandQuayProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace GustCheck
open Quick Fleet
open First.Inland.Arch (window)
open Latitude.Dawn (Done)
open FineCheck (proto)

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def bid (V : Cells) (v : TinyNative.Vec) (a w : Values) (js : Cached.Bookings)
    (f : Shelf ℤ) (r : Values) (q : Prism.Profile) :=
  if q.pieces.isEmpty then schurTest V w (First.Inland.Propel.spin V w r) r
  else
    let b := Prism.diagonal V w r q.base
    let M := Offset.candidate V w r b
    every (fun i => decide (0 < TinyNative.Delta.entry w i ∧ 0 < TinyNative.Delta.entry r i)) &&
      Quay.certify V v M w r (Reuse.tables js f w M.D a) q.pieces

def single (U V : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Prism.Profile) :=
  let w := Ketch.steps U a ys n q.warm
  let js := Transit.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  bid V v a w js f r q


theorem single_eq (U V : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Prism.Profile) :
    single U V v a ys n q = First.Inland.Tack.single U V v a ys n q := by
  simp only [single,First.Inland.Tack.single,Ketch.steps_eq,Transit.arrange_eq,bid,First.Inland.Tack.bid,Quay.certify_eq]

theorem single_func (U V : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) :
    single U V v a ys n = First.Inland.Tack.single U V v a ys n :=
  funext (single_eq _ _ _ _ _ _)

theorem layers_eq (d : Desk) (p : TinyNative.Delta.Directed.Pair) (ts : List Sky.Tile) :
    Gust.layers (PairedRates.prepare d.rates) d p ts = Spray.layers d p ts := by
  simp only [Gust.layers,Spray.layers,Mast.retain_eq]

def check (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let cache := Ketch.board d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (Floe.atBest x f cache).funded (contract U a)
  let layers := Gust.layers bundle d p cache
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

theorem check_eq (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind)
    (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    check (PairedRates.prepare x.desk.rates) v f x a j n qs = FineCheck.check v f x a j n qs := by
  simp only [check,FineCheck.check,Ketch.board_eq,Surf.precompute,funext Fleet.surf_strip_eq,
    Quick.precompute,layers_eq,single_func]

variable (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def scan (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (bundle : PairedRates.Bundle) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && check bundle ν (C.slab a s.stop) y credit s.steps s.turns qs) && scan b x bundle s.stop ss

def rows (a b : ℚ) (ss : List RunRow) :=
  let x := proto C
  scan C ν credit qs b x (PairedRates.prepare x.desk.rates) a ss

theorem scan_eq (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (a : ℚ) (ss : List RunRow) :
    scan C ν credit qs b x (PairedRates.prepare x.desk.rates) a ss = FineCheck.scan C ν credit qs b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    simp only [scan,FineCheck.scan,ih]
    let f := C.slab a s.stop
    let y := x.withRow f.baseFrame (corridors s.path)
    have he : check (PairedRates.prepare x.desk.rates) ν f y credit s.steps s.turns qs =
        FineCheck.check ν f y credit s.steps s.turns qs :=
      check_eq ν f y credit s.steps s.turns qs
    rw [he]

def verify (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000) &&
    rows (window i j false) ν credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RunRow}
    (h : verify ν credit qs i j a b ss = true) : Done a b i j := by

  apply FineCheck.lift ν credit qs
  simpa only [verify,FineCheck.verify,rows,FineCheck.rows,scan_eq] using h

end GustCheck

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
