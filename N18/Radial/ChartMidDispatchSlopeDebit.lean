import N18.Radial.ChartMidDispatchSlopePost
import N18.Radial.ChartFirstBasalCharge

namespace N18.Radial.Fast.Refine.Latitude.LocalSplit

open Till (Note Bids Panel line branch row square)
open N18.Interpolation.LabelLaw.Ball.Chart
open Signal (neg)
open Dispatch (applied)
open Streaming (sort)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {n : ℕ} (pay : ByRule.Rule n)

def debit (z : ℤ) : ℕ → Spacing → Floor → Till.Panel → Book n → Book n
  | 0,W,d,q,B => Latitude.pick pay W d (view q) B
  | k+1,W,d,q,B =>
    match choose z q (neg q false) (neg q true) with
    | none => Latitude.pick pay W d (view q) B
    | some a =>
      let sub (b : Bool) := debit z k (W.branch a b) (d.branch a b) (branch q (line q a) a b)
      sub true (sub false B)

theorem debit_eq (z : ℤ) (k : ℕ) (W : Spacing) (d : Floor)
    (q : Till.Panel) (xs : Bids) (B : Book n) :
    applied pay B (paths z k W d q xs).toList = debit pay z k W d q (applied pay B xs.toList) := by
  induction k generalizing W d q xs with
  | zero => exact post_ok _ _ _ _ _ _
  | succ k ih =>
    rw [paths,debit]
    cases choose z q (neg q false) (neg q true) <;> simp only [post_ok,ih]

end N18.Radial.Fast.Refine.Latitude.LocalSplit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine First First.Rules North Fast.Refine.Latitude

variable {n : ℕ} {pay : ByRule.Rule n} {d : Fast.Refine.Floor} {D : First.Corners}
    {Q : Till.Panel} {P : Plane} {W : Spacing} {T : Mesh.Tile}

open Fast.Refine.Latitude.LocalSplit

theorem local_split (z : ℤ) (hp : Pays pay) (h : Aligned (view Q) P)
    (hw : Fits W T) (hd : Below d D) (g : Box.Pair) (k : ℕ) (B : Book n) :
    Paid T g P D B (debit pay z k W d Q B) := by
  induction k generalizing B T P W Q d D with
  | zero => exact choose_ok hp h hw hd _ _
  | succ k ih =>
    rw [debit]
    split
    · exact choose_ok hp h hw hd _ _
    · next a e =>
      have j (b : Bool) : Aligned (view (Till.branch Q (Till.line Q a) a b))
          (P.restrict a b) := by rw [next_eq]; exact h.branch a b
      exact Paid.join T g P D a
        (ih (j false) (hw.branch a false) (hd.branch a false) _)
        (ih (j true) (hw.branch a true) (hd.branch a true) _)

end Chart.Latitude
end
end N18.Interpolation.LabelLaw.Ball
