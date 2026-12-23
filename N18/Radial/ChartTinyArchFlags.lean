import N18.Radial.ChartMidShortProof
import N18.Radial.ChartMidTickProof
import N18.Radial.ChartTinyArchHarborRows
import N18.Radial.ChartTinyDeltaFlags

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
open TinyNative.Delta.Flags
set_option maxHeartbeats 100000

theorem maximum_zero (l h : ℤ) (cs : List Rank.Control) :
    Rank.maximum l h 0 cs 0 = feasible cs := by
  induction cs with
  | nil => simp [Rank.maximum,feasible]
  | cons c cs ih =>
    by_cases ha : 0 ≤ c.a
    · simp [Rank.maximum,Rank.bound,not_lt.mpr ha,ih,feasible,ha]
    · simp [Rank.maximum,Rank.bound,lt_of_not_ge ha,feasible,ha]

theorem rate_eq (l h v : ℤ) (e : Curve.Data) :
    Flags.rate l h v e (guide e) = Curve.rate l h v e := by
  by_cases hv : v = 0
  · subst v
    by_cases hl : l = 0
    · subst l
      simp only [Flags.rate,Curve.rate,guide,if_true,maximum_zero]
      unfold feasible
      split <;> simp [maximum_zero,feasible]
    · simp only [Flags.rate,Curve.rate,guide,if_true,if_neg hl,maximum_zero]
  simp only [Flags.rate,if_neg hv]

theorem fast_marks_eq (v : TinyNative.Vec) (M : Rank.Model) (w a : Values) (es : Shelf Curve.Data)
    (l : ℤ) (s : Rank.Segment) :
    Flags.marks v M w a es (guides es) l s = TinyNative.Delta.Bound.marks v M w a es l s := by
  have h : Flags.raw v M.u es (guides es) l s = Curve.marks v M.u es l s := by
    refine shelf_eq _ _ (fun i => ?_)
    simp only [Flags.raw,Curve.marks,guides,entry_create,entry_face,rate_eq]
  simp only [Flags.marks,TinyNative.Delta.Bound.marks,h]

theorem fast_covers_eq (v : TinyNative.Vec) (M : Rank.Model) (w a : Values) (es : Shelf Curve.Data)
    (l : ℤ) (ss : List Rank.Segment) :
    Flags.covers v M w a es (guides es) l ss = TinyNative.Delta.Bound.covers v M w a es l ss := by
  induction ss generalizing l with
  | nil => rfl
  | cons s ss ih =>
    simp only [Flags.covers,TinyNative.Delta.Bound.covers,Flags.passed,
      TinyNative.Delta.Bound.passed,fast_marks_eq,ih]

theorem fast_certify_eq (U : Cells) (v : TinyNative.Vec) (M : Rank.Model) (w a : Values)
    (es : Shelf Curve.Data) (ss : List Rank.Segment) :
    Flags.certify U v M w a es ss = TinyNative.Delta.Bound.certify U v M w a es ss := by
  simp only [Flags.certify,TinyNative.Delta.Bound.certify,fast_covers_eq]

theorem assigned_eq (ys : List Block) (w : Values) :
    Ticks.arrange ys w = Cached.arrange ys w := Ticks.arrange_eq ys w

theorem flag_ready_eq (U : Cells) (v : TinyNative.Vec) (a : Values) (ys : List Block)
    (w : Values) (b : ℚ) (ss : List Rank.Segment) :
    Flags.ready U v a ys w b ss = Cached.ready U v a ys w b ss := by
  simp only [Flags.ready,Cached.ready,assigned_eq,fast_certify_eq]

theorem flag_priced (x : Desk) (a : Values) (j n : ℕ) (z : Values)
    (b : ℚ) (ss : List Rank.Segment) :
    Flags.check x a j n z b ss = Harbor.priced x a j n z b ss := by
  simp only [Flags.check,Harbor.priced,Incremental.retainedClips_eq,Rolling.retainedClips_eq,
    Flags.valid,Cached.valid,flag_ready_eq]

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
