import N18.Radial.ChartTinyArchSprayRows
import N18.Radial.ChartTinyDeltaMoorProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace MoorCheck
open Quick Fleet
open First.Inland.Tack (single)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)
open SprayCheck (proto)

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def check (v : SprayCheck.Plan) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := Surf.precompute d
  let cache := Fjord.board d.frame ts
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (Moor.front x cache).funded (contract U a)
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


theorem check_eq (v : SprayCheck.Plan) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    check v x a j n qs = SprayCheck.check v x a j n qs := by
  simp only [check,SprayCheck.check,Moor.front_eq]

variable (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def scan (b : ℚ) (x : TinyNative.Delta.Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && check ν y credit s.steps s.turns qs) && scan b x s.stop ss

def rows (a b : ℚ) (ss : List RunRow) := scan C ν credit qs b (proto C) a ss


theorem scan_eq (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (a : ℚ) (ss : List RunRow) :
    scan C ν credit qs b x a ss = SprayCheck.scan C ν credit qs b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    rw [scan,SprayCheck.scan,check_eq,ih]

def verify (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000) &&
    rows (window i j false) ν credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RunRow}
    (h : verify ν credit qs i j a b ss = true) : Done a b i j := by

  apply SprayCheck.lift ν credit qs
  simpa only [verify,SprayCheck.verify,rows,SprayCheck.rows,scan_eq] using h

end MoorCheck

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
