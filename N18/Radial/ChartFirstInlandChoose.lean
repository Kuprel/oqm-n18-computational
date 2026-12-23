import N18.Radial.ChartFirstInlandWarm

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Endpoint
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

open Inland.Arch (window prototype)
open N18.Radial.TinyNative.Delta.Quick

def bid (L R : Desk) (w r : Values) :=
  (L.allowed && schurTest L.kernel w (perron L.kernel w r) r) &&
    (R.allowed && schurTest R.kernel w (perron R.kernel w r) r)

/-- The search may stop as soon as the exact charges pass both endpoint tests. -/
def tryWeights (U : Cells) (L R : Desk) (ys : List TinyNative.Delta.Block) :
    ℕ → Values → Bool
  | 0,w => bid L R w (charges ys w)
  | k+1,w =>
    let r := charges ys w
    bid L R w r || tryWeights U L R ys k (nextWeights U w r)

theorem witness {U : Cells} {L R : Desk} {ys : List TinyNative.Delta.Block}
    {n : ℕ} {z : Values} (h : tryWeights U L R ys n z = true) :
    ∃ w, bid L R w (charges ys w) = true := by
  induction n generalizing z with
  | zero => exact ⟨z,h⟩
  | succ n ih =>
    rw [tryWeights,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨z,h⟩
    exact ih h

def cover (x L R : Desk) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := chargeFor x ts
  let bs := stockFor x p ts
  let ys := (Shared.retainedClips x n bs).map Clip.decode
  x.allowed && checkCharge p && bs.all Clip.ok && tryWeights x.kernel L R ys m z

theorem valid {x : Desk} {l u : ℚ} {n m : ℕ} {z : Values}
    (h : cover x (block l) (block u) n m z = true) :
    ∃ w, test x (edge l) (edge u) n 0 w = true := by
  simp only [cover,Shared.retainedClips_eq] at h
  obtain ⟨a,d⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨w,e⟩ := witness d
  refine ⟨w,?_⟩
  rw [← both_eq]
  exact (Bool.and_eq_true ..).mpr ⟨a,e⟩

variable (C : Belt)

def run (b : ℚ) (x L R : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && cover y L R s.steps s.turns s.warm) && run b x L R s.stop ss

theorem certified {a b : ℚ} {x : Desk} {ss : List RunRow}
    (h : run C b x (block C.l) (block C.u) a ss = true) :
    ∃ ts, checks C b x (edge C.l) (edge C.u) a ts = true := by
  induction ss generalizing a with
  | nil => exact ⟨[],h⟩
  | cons s ss ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨⟨u,v⟩,g⟩ := h
    obtain ⟨w,e⟩ := valid v
    obtain ⟨ts,p⟩ := ih g
    refine ⟨{ s with warm := w, turns := 0 } :: ts,?_⟩
    simp only [checks,Bool.and_eq_true]
    exact ⟨⟨u,e⟩,p⟩

def decideRows (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    run C (1000000-(a:ℚ)) (prototype C) (block C.l) (block C.u) (1000000-(b:ℚ)) ss

theorem decideRowsLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : decideRows i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  obtain ⟨p,q⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨ts,v⟩ := certified _ q
  exact fullLift (ss := ts) (polar := polar) ((Bool.and_eq_true ..).mpr ⟨p,v⟩)

end Chart.First.Inland.Endpoint
end
end N18.Interpolation.LabelLaw.Ball
