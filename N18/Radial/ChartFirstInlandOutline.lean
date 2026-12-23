import N18.Radial.ChartFirstInlandTicks
import N18.Radial.ChartMidOutlineProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Endpoint
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

open Inland.Arch (window prototype)
open N18.Radial.TinyNative.Delta.Quick

def castCover (x L R : Desk) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := chargeFor x ts
  let bs := Outline.stockFor x p ts
  let ys := (Incremental.retainedClips x n bs).map Clip.decode
  x.allowed && checkCharge p && bs.all Clip.ok && tryTicks x.kernel L R ys m z

theorem castCover_eq (x L R : Desk) (n m : ℕ) (z : Values) :
    castCover x L R n m z = cover x L R n m z := by
  simp only [castCover,cover,Outline.stockFor_eq,tryTicks_eq,Incremental.retainedClips_eq,Shared.retainedClips_eq]

variable (C : Belt)

def castRoute (b : ℚ) (x L R : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && castCover y L R s.steps s.turns s.warm) && castRoute b x L R s.stop ss

theorem castRoute_eq (b : ℚ) (x L R : Desk) (a : ℚ) (ss : List RunRow) :
    castRoute C b x L R a ss = run C b x L R a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => simp only [castRoute,run,castCover_eq,ih]

def castRows (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    castRoute C (1000000-(a:ℚ)) (prototype C) (block C.l) (block C.u) (1000000-(b:ℚ)) ss

theorem castRowsLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : castRows i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  apply decideRowsLift (polar := polar) (ss := ss)
  simpa only [decideRows,castRows,castRoute_eq] using h

end Chart.First.Inland.Endpoint
end
end N18.Interpolation.LabelLaw.Ball
