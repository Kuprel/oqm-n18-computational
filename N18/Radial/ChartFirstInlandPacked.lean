import N18.Radial.ChartFirstInlandPairRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Endpoint
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

open Inland.Arch (prototype window)
open Tiny.Arch.Fleet TinyNative.Delta.Quick

/-- Use the assembled table explicitly to avoid rebuilding a row inside the tariff loop. -/
def block (c : ℚ) := prototype ⟨c,c,true⟩

theorem block_eq (c : ℚ) : (block c).kernel = edge c := by
  simp only [block,prototype,Inland.Arch.desk_eq,boardDesk,Inland.Arch.kernel,
    edge,Belt.slab]

def both (x : Desk) (L R : Desk) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := chargeFor x ts
  let bs := stockFor x p ts
  let ys := (retainedClips x n bs).map Clip.decode
  let w := refineWeights x.kernel ys m z
  let r := charges ys w
  x.allowed && checkCharge p && bs.all Clip.ok &&
    ((L.allowed && schurTest L.kernel w (perron L.kernel w r) r) &&
    (R.allowed && schurTest R.kernel w (perron R.kernel w r) r))

theorem node_eq (c : ℚ) : (block c).nodes = Native.table := by
  simp only [block,prototype,Inland.Arch.desk_eq,boardDesk]

theorem both_eq (x : Desk) (l u : ℚ) (n m : ℕ) (z : Values) :
    both x (block l) (block u) n m z = test x (edge l) (edge u) n m z := by
  simp only [both,test,pair,pin,Desk.allowed,node_eq,block_eq]

variable (C : Belt)

def collect (b : ℚ) (x L R : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && both y L R s.steps s.turns s.warm) && collect b x L R s.stop ss

theorem collect_eq (b : ℚ) (x : Desk) (a : ℚ) (ss : List RunRow) :
    collect C b x (block C.l) (block C.u) a ss =
      checks C b x (edge C.l) (edge C.u) a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    simp only [collect,checks,both_eq,ih]

def fast (C : Belt) (a b : ℚ) (ss : List RunRow) :=
  collect C b (prototype C) (block C.l) (block C.u) a ss

def packed (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    fast (window i j polar) (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem packedLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : packed i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  apply fullLift (polar := polar) (ss := ss)
  simpa only [full,batch,packed,fast,collect_eq] using h

end Chart.First.Inland.Endpoint
end
end N18.Interpolation.LabelLaw.Ball
