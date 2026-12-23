import N18.Radial.ChartFirstInlandTwinCache
import N18.Radial.ChartFirstInlandMarkProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.TwinRows
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def improved (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (n m : ℕ) (z : Values) :=
  let d := x.desk
  let ts := Quick.precompute d
  let bs := Sky.board d.frame ts
  let v := contract d.kernel a
  let p := (Port.front x bs).funded v
  let vs := Cloud.stock (Jet.rows 0 d p bs)
  let zs := Mark.retainedClips d n vs
  let ys := Sail.trim (Upfront.late v) (zs.map Clip.decode)
  TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    vs.all Clip.ok && checkBlocks ys && Crosswind.choose d.kernel L R a ys m z

theorem improved_eq (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (n m : ℕ) (z : Values) :
    improved x L R a n m z = Crosswind.check x L R a n m z := by
  simp only [improved,Crosswind.check,Mark.retainedClips_eq,Bounds.retainedClips_eq]

variable (credit : Values) (C : Belt)

def test (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && improved y L R credit s.steps s.turns s.warm) &&
      test b x L R s.stop ss

theorem test_eq (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (L R : Cells)
    (a : ℚ) (ss : List RunRow) :
    test credit C b x L R a ss = Crosswind.scan credit C b x L R a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => rw [test,Crosswind.scan,improved_eq,ih]

def fast (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  let r := Crosswind.cache C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    test credit C (1000000-(a:ℚ)) r.1 r.2.low.read r.2.high.read (1000000-(b:ℚ)) ss

theorem fastLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : fast credit i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  simp only [fast,test_eq,Crosswind.cache_fst,Crosswind.cache_low,Crosswind.cache_high] at h
  exact Crosswind.fullLift credit (polar:=polar) (ss:=ss) h

end Chart.First.Inland.TwinRows
end
end N18.Interpolation.LabelLaw.Ball
