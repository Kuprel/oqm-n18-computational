import N18.Radial.ChartMidPeelProof
import N18.Radial.ChartTinyArchCondensedVerify
import N18.Radial.ChartTinyDeltaCached

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick
set_option maxHeartbeats 60000

open TinyNative.Delta.Cached

theorem shelf_eq {α : Type} (x y : Shelf α) (h : ∀ i, TinyNative.Delta.entry x i = TinyNative.Delta.entry y i) : x = y := by
  apply _root_.Vector.ext
  intro j hj
  apply _root_.Vector.ext
  intro k hk
  exact h (⟨j,hj⟩,true,⟨k,hk⟩)

theorem arranged_eq (ys : List Block) (w : Values) (i : Axis) :
    TinyNative.Delta.entry (Cached.arrange ys w) i = (events (bids ys w) i).mergeSort (fun a b => a.p ≤ b.p) := by
  simp only [Cached.arrange,entry_create]
  rfl

theorem balanced_eq (ys : List Block) (w a : Values) (i : Axis) :
    TinyNative.Delta.entry (Cached.balances (Cached.arrange ys w) a) i = Reserve.score (TinyNative.Delta.entry a i) (events (bids ys w) i) := by
  simp only [Cached.balances,entry_create,entry_face,arranged_eq]
  rfl

theorem awards_eq (ys : List Block) (w a : Values) :
    Cached.quotes (Cached.balances (Cached.arrange ys w) a) = Reserve.charges a ys w := by
  refine shelf_eq _ _ (fun i => ?_)
  simp only [Cached.quotes, Reserve.charges, entry_create,balanced_eq]

theorem packet_eq (ys : List Block) (w D a : Values) (i : Axis) :
    Cached.packet (TinyNative.Delta.entry w i) (TinyNative.Delta.entry D i) (TinyNative.Delta.entry a i)
      (TinyNative.Delta.entry (Cached.arrange ys w) i) (TinyNative.Delta.entry (Cached.balances (Cached.arrange ys w) a) i) =
      Curve.bundle (TinyNative.Delta.entry w i) (TinyNative.Delta.entry D i) (TinyNative.Delta.entry a i) (events (bids ys w) i) := by
  simp only [arranged_eq,balanced_eq]
  rfl

theorem ledgers_eq (ys : List Block) (w D a : Values) :
    Cached.tables (Cached.arrange ys w) (Cached.balances (Cached.arrange ys w) a) w D a =
      Curve.tables ys w D a := by
  refine shelf_eq _ _ (fun i => ?_)
  simp only [Cached.tables, Curve.tables,entry_create,packet_eq]

theorem ready_eq (U : Cells) (v : TinyNative.Vec) (a : Values) (ys : List Block) (w : Values)
    (b : ℚ) (ss : List Rank.Segment) :
    Cached.ready U v a ys w b ss = Condensed.ready U v a ys w b ss := by
  simp only [Cached.ready,Condensed.ready,awards_eq,ledgers_eq]

theorem cached_eq (x : Desk) (a : Values) (j n : ℕ) (z : Values) (b : ℚ) (ss : List Rank.Segment) :
    Cached.check x a j n z b ss = Condensed.check x a j n z b ss := by
  simp only [Cached.check,Condensed.check,Shared.retainedClips_eq,Cached.valid,Condensed.valid,ready_eq]

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
