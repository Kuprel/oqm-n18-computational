import N18.Radial.ChartFirstInlandShort
import N18.Radial.ChartMidTickProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Endpoint
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

open Inland.Arch (window prototype)
open N18.Radial.TinyNative.Delta.Quick

def tryTicks (U : Cells) (L R : Desk) (ys : List TinyNative.Delta.Block) :
    ℕ → Values → Bool
  | 0,w => bid L R w (Ticks.charges ys w)
  | k+1,w =>
    let r := Ticks.charges ys w
    bid L R w r || tryTicks U L R ys k (nextWeights U w r)

theorem tryTicks_eq (U : Cells) (L R : Desk) (ys : List TinyNative.Delta.Block)
    (k : ℕ) (w : Values) :
    tryTicks U L R ys k w = tryWeights U L R ys k w := by
  induction k generalizing w with
  | zero => simp only [tryTicks,tryWeights,Ticks.charges_eq]
  | succ k ih => simp only [tryTicks,tryWeights,Ticks.charges_eq,ih]

def tickCover (x L R : Desk) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := chargeFor x ts
  let bs := stockFor x p ts
  let ys := (Incremental.retainedClips x n bs).map Clip.decode
  x.allowed && checkCharge p && bs.all Clip.ok && tryTicks x.kernel L R ys m z

theorem tickCover_eq (x L R : Desk) (n m : ℕ) (z : Values) :
    tickCover x L R n m z = cover x L R n m z := by
  simp only [tickCover,cover,tryTicks_eq,Incremental.retainedClips_eq,Shared.retainedClips_eq]

variable (C : Belt)

def tickRoute (b : ℚ) (x L R : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && tickCover y L R s.steps s.turns s.warm) && tickRoute b x L R s.stop ss

theorem tickRoute_eq (b : ℚ) (x L R : Desk) (a : ℚ) (ss : List RunRow) :
    tickRoute C b x L R a ss = run C b x L R a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => simp only [tickRoute,run,tickCover_eq,ih]

def tickRows (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    tickRoute C (1000000-(a:ℚ)) (prototype C) (block C.l) (block C.u) (1000000-(b:ℚ)) ss

theorem tickRowsLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : tickRows i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  apply decideRowsLift (polar := polar) (ss := ss)
  simpa only [decideRows,tickRows,tickRoute_eq] using h

end Chart.First.Inland.Endpoint
end
end N18.Interpolation.LabelLaw.Ball
