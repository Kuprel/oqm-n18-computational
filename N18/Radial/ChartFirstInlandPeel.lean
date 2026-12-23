import N18.Radial.ChartFirstInlandPacked
import N18.Radial.ChartMidPeelProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Endpoint
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

open Inland.Arch (prototype window)
open Tiny.Arch.Fleet TinyNative.Delta.Quick

def payout (x : Desk) (L R : Desk) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := chargeFor x ts
  let bs := stockFor x p ts
  let ys := (Shared.retainedClips x n bs).map Clip.decode
  let w := refineWeights x.kernel ys m z
  let r := charges ys w
  x.allowed && checkCharge p && bs.all Clip.ok &&
    ((L.allowed && schurTest L.kernel w (perron L.kernel w r) r) &&
    (R.allowed && schurTest R.kernel w (perron R.kernel w r) r))

theorem payout_eq (x : Desk) (l u : ℚ) (n m : ℕ) (z : Values) :
    payout x (block l) (block u) n m z = test x (edge l) (edge u) n m z := by
  simp only [payout,test,pair,pin,Desk.allowed,node_eq,block_eq,Shared.retainedClips_eq]

variable (C : Belt)

def batchRows (b : ℚ) (x L R : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && payout y L R s.steps s.turns s.warm) && batchRows b x L R s.stop ss

theorem batchRows_eq (b : ℚ) (x : Desk) (a : ℚ) (ss : List RunRow) :
    batchRows C b x (block C.l) (block C.u) a ss =
      checks C b x (edge C.l) (edge C.u) a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    simp only [batchRows,checks,payout_eq,ih]

def purse (C : Belt) (a b : ℚ) (ss : List RunRow) :=
  batchRows C b (prototype C) (block C.l) (block C.u) a ss

def peel (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    purse (window i j polar) (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem peelLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : peel i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  apply fullLift (polar := polar) (ss := ss)
  simpa only [full,batch,peel,purse,batchRows_eq] using h

end Chart.First.Inland.Endpoint
end
end N18.Interpolation.LabelLaw.Ball
