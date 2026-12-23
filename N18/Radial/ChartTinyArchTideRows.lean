import N18.Radial.ChartTinyArchTidePaid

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

open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)

structure Ready where
  x : TinyNative.Delta.Directed.Wind
  left : Cells
  right : Cells

def proto (C : Belt) : Ready :=
  ⟨Bay.wind (C.slab 0 0) (fun _ => []),endpoint C.l,endpoint C.u⟩

def prepare (C : Belt) : Ready :=
  let d := TinyNative.stash Native.table
  let low := lowPairs.map (Pole.Native.entry true)
  let high := highPairs.map (Pole.Native.entry false)
  let m := TinyNative.Thin.matrixCache (low.map (TinyNative.Entry.patch d.val))
  let n := TinyNative.Thin.matrixCache (high.map (TinyNative.Entry.patch d.val))
  let l := C.l/(3/50)
  let u := C.u/(3/50)
  let v := C.slab 0 0
  let a := TinyNative.Delta.Directed.rawClip m.read n.read l u
  let b := TinyNative.Thin.hull (TinyNative.Thin.point m.read n.read l)
    (TinyNative.Thin.point m.read n.read u)
  let e := TinyNative.Thin.arc m.read n.read l u
  let x : TinyNative.Delta.Directed.Wind := ⟨a.read,b.read,⟨d.val,e.read,
    (TinyNative.stash Pole.tariff).val,(TinyNative.stash Wing.capacity).val,
    v.baseFrame,First.Inland.Arch.books v,corridors (fun _ => [])⟩⟩
  let L := TinyNative.Delta.Directed.rawClip m.read n.read l l
  let R := TinyNative.Delta.Directed.rawClip m.read n.read u u
  ⟨x,L.read,R.read⟩

theorem prepare_eq (C : Belt) : prepare C = proto C := by
  simp only [prepare,proto,Bay.wind,TinyNative.Thin.wind,endpoint,Arch.Directed.rawAt,
    TinyNative.Delta.Directed.raw,TinyNative.Thin.matrixCache_eq,Belt.slab]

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

theorem cons (a b : ℚ) (s : RunRow) (ss : List RunRow) :
    solves fan C ν credit qs a b (s::ss) =
      (found fan (C.slab a s.stop) ν credit qs s.path s.steps s.turns &&
        solves fan C ν credit qs s.stop b ss) := by
  simp only [solves,prepare_eq,scan]
  rfl

theorem nil (a b : ℚ) :
    solves fan C ν credit qs a b [] = decide (b ≤ a) := by
  simp only [solves,scan]

end Tide

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
