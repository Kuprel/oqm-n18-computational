import N18.Radial.ChartFirstInlandPassageProof
import N18.Radial.ChartTinyArchSaltRows
import N18.Radial.ChartTinyDeltaMoorProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Breakwater
open Quick TinyNative.Delta.Directed Cloud

def check (ν : Nat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := Surf.precompute d
  let bs := Fjord.board d.frame ts
  let U := (Salt.board x.raw d.kernel).read
  let p := (Moor.front x bs).funded (contract U a)
  let rs := Salt.rows d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Passage.retainedClips d j vs
  let zz := Passage.retainedClips {d with kernel := U} (ν*j) zs
  let ys := Sail.trim y (zz.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

theorem check_eq (ν : ℕ) (x : Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    check ν x a j n qs = Shallows.check ν x a j n qs := by
  simp only [check,Shallows.check,Moor.front_eq,Passage.retainedClips_eq,Mark.retainedClips_eq]

end Breakwater

namespace Belt
variable (C : Belt) (ν : ℕ) (credit : Values) (qs : List Prism.Profile)

def moorChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Breakwater.check ν y credit s.steps s.turns qs) && moorChecks b x s.stop ss

def moorRows (a b : ℚ) (ss : List RunRow) := C.moorChecks ν credit qs b C.surfProto a ss

theorem moorChecks_eq (b : ℚ) (x : Directed.Wind) (a : ℚ) (ss : List RunRow) :
    C.moorChecks ν credit qs b x a ss = C.saltChecks ν credit qs b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => rw [moorChecks,saltChecks,Breakwater.check_eq,ih]

theorem moorRows_eq (a b : ℚ) (ss : List RunRow) :
    C.moorRows ν credit qs a b ss = C.saltRows ν credit qs a b ss :=
  C.moorChecks_eq ν credit qs b C.surfProto a ss

end Belt
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
