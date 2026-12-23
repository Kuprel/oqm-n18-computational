import N18.Radial.ChartFirstInlandPledge
import N18.Radial.ChartFirstInlandCreditRows
import N18.Radial.ChartFirstInlandWind
import N18.Radial.ChartFirstInlandHalfPair
import N18.Radial.ChartTinyArchShoreRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Crosswind
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def choose (U L R : Cells) (a : Values) (ys : List TinyNative.Delta.Block) :
    ℕ → Values → Bool
  | 0,w =>
    let r := Credit.scores a ys w
    Propel.pin L w r && Propel.pin R w r
  | n+1,w =>
    let r := Credit.scores a ys w
    (Propel.pin L w r && Propel.pin R w r) ||
      choose U L R a ys n (nextWeights U w r)

theorem witness {U L R : Cells} {a z : Values} {ys : List TinyNative.Delta.Block} {n : ℕ}
    (h : choose U L R a ys n z = true) :
    ∃ w, Propel.pin L w (Reserve.charges a ys w) = true ∧
      Propel.pin R w (Reserve.charges a ys w) = true := by
  induction n generalizing z with
  | zero =>
    rw [choose,Credit.scores_eq,Bool.and_eq_true] at h
    exact ⟨z,h⟩
  | succ n ih =>
    rw [choose,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Credit.scores_eq,Bool.and_eq_true] at h
      exact ⟨z,h⟩
    exact ih h

def check (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (n m : ℕ) (z : Values) :=
  let d := x.desk
  let ts := Quick.precompute d
  let bs := Sky.board d.frame ts
  let v := contract d.kernel a
  let p := (Port.front x bs).funded v
  let vs := Cloud.stock (Jet.rows 0 d p bs)
  let zs := Bounds.retainedClips d n vs
  let ys := Sail.trim (Upfront.late v) (zs.map Clip.decode)
  TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    vs.all Clip.ok && checkBlocks ys && choose d.kernel L R a ys m z

def slow (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (n m : ℕ) (z : Values) :=
  let d := x.desk
  let ts := Quick.precompute d
  let v := contract d.kernel a
  let p := (Shade.prepared x.raw (Shade.panels d.nodes d.frame ts)).funded v
  let vs := Berth.stock d p ts
  let zs := Quick.retainedClips d n vs
  let ys := (zs.map Clip.decode).map (Reserve.adjust (Upfront.late v))
  TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    vs.all Clip.ok && checkBlocks ys && choose d.kernel L R a ys m z

open Tiny.Arch.Light Tiny.Arch.ShadePay Tiny.Arch.Directed Fleet

theorem check_eq (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (n m : ℕ) (z : Values) : check x L R a n m z = slow x L R a n m z := by
  simp only [check,slow,ShoreCheck.rows_eq,Port.front_eq,Sky.prepare_eq,Berth.stock_eq,
    Bounds.retainedClips_eq,Shade.prepay,Shade.prepare_eq,sail_trim]

end Chart.First.Inland.Crosswind
end
end N18.Interpolation.LabelLaw.Ball
