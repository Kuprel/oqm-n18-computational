import N18.Radial.ChartFirstInlandOrbitPair
import N18.Radial.ChartTinyArchPairVerify

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Credit
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta


open Tiny.Cap.FastCheck
open Inland.Arch (window)
open N18.Radial.TinyNative.Delta.Quick


/-- The sparse event stream accounts for the part of the offer which
was paid before the Schur comparison. -/
def scores (a : Values) (bs : List TinyNative.Delta.Block) (w : Values) :=
  let es := Ticks.entries (Ticks.offer bs w)
  create fun i => toQ (Reserve.score (TinyNative.Delta.entry a i) (TinyNative.Delta.entry es i))

theorem scores_eq (a : Values) (bs : List TinyNative.Delta.Block) (w : Values) :
    scores a bs w = Reserve.charges a bs w := by
  simp only [scores,Reserve.charges,Ticks.offer_eq,Ticks.entries_eq]

def adjust (v : Values) (bs : List TinyNative.Delta.Block) :=
  let t := Ticks.table v
  bs.map fun b =>
    let h := Ticks.upper t v b.e
    { b with low := b.low-h, high := b.high-h }

theorem adjust_eq (v : Values) (bs : List TinyNative.Delta.Block) :
    adjust v bs = bs.map (Reserve.adjust v) := by
  simp only [adjust,Ticks.upper_eq]
  rfl

def choose (D : TinyNative.Key → TinyNative.Node) (U L R : Cells)
    (a : Values) (ys : List TinyNative.Delta.Block) : ℕ → Values → Bool
  | 0,w =>
    let r := scores a ys w
    Paired.pin D L w r && Paired.pin D R w r
  | n+1,w =>
    let r := scores a ys w
    (Paired.pin D L w r && Paired.pin D R w r) ||
      choose D U L R a ys n (nextWeights U w r)

theorem witness {D : TinyNative.Key → TinyNative.Node} {U L R : Cells}
    {a z : Values} {ys : List TinyNative.Delta.Block} {n : ℕ}
    (h : choose D U L R a ys n z = true) :
    ∃ w, Paired.both D L R a w ys = true := by
  induction n generalizing z with
  | zero => exact ⟨z,by simpa only [choose,Paired.both,scores_eq] using h⟩
  | succ n ih =>
    rw [choose,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨z,by simpa only [Paired.both,scores_eq] using h⟩
    exact ih h

def cover (x : Desk) (L R : Cells) (a : Values) (j n : ℕ) (z : Values) :=
  let ts := precompute x
  let v := contract x.kernel a
  let p := Split.early (Fees.chargeFor x ts) v
  let bs := Outline.stockFor x p ts
  let ys := adjust (Split.late v) ((Incremental.retainedClips x j bs).map Clip.decode)
  x.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && checkCharge p &&
    bs.all Clip.ok && (checkBlocks ys && choose x.nodes x.kernel L R a ys n z)

set_option maxHeartbeats 1600000

theorem valid {x : Desk} {L R : Cells} {a z : Values} {j n : ℕ}
    (h : cover x L R a j n z = true) :
    ∃ w, Paired.check x L R a j 0 w = true := by
  simp only [cover,Fees.chargeFor_eq,Outline.stockFor_eq,Incremental.retainedClips_eq,adjust_eq] at h
  obtain ⟨g,h⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨v,q⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨w,p⟩ := witness q
  refine ⟨w,?_⟩
  exact (Bool.and_eq_true ..).mpr ⟨g,(Bool.and_eq_true ..).mpr ⟨v,p⟩⟩

def first (u : ℕ) : Values :=
  create fun i => if i.1.val = 0 ∧ i.2.2.val = 0 then (u:ℚ)/1000000 else 0

end Chart.First.Inland.Credit
end
end N18.Interpolation.LabelLaw.Ball
