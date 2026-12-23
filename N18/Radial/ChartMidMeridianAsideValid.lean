import N18.Radial.ChartMidMeridianAside
import N18.Radial.ChartTinyFocusCertified

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {u : Axis → ℝ} {all kept : List Meter.Bucket} {p : Axis → ℚ}

inductive Valid (u : Axis → ℝ) : List Meter.Bucket → List Meter.Bucket → Prop
  | nil : Valid u [] []
  | keep {bs cs} (b : Meter.Bucket) (h : Valid u bs cs) : Valid u (b :: bs) (b :: cs)
  | skip {bs cs} (b : Meter.Bucket) (p : Axis → ℚ) (hp : ∀ i, u i ≤ (p i:ℝ))
      (hz : Meter.bucketWidth (Meter.series p) b = 0) (h : Valid u bs cs) :
      Valid u (b :: bs) cs

theorem init (u : Axis → ℝ) (bs : List Meter.Bucket) : Valid u bs bs := by
  induction bs with
  | nil => exact .nil
  | cons b _ ih => exact .keep b ih

def charged (p : Meter.Grid) (b : Meter.Bucket) := decide (Meter.bucketWidth p b ≠ 0)

theorem accumulated (p : Meter.Grid) (bs : List Meter.Bucket) (x : Aside.Pending) :
    (bs.foldl (Aside.add p) x).sum = bs.foldl (Meter.collect p) x.sum ∧
    (bs.foldl (Aside.add p) x).kept.reverse = x.kept.reverse ++ bs.filter (charged p) := by
  induction bs generalizing x with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,List.foldl_cons,List.filter_cons,(ih _).1,(ih _).2]
    by_cases h : Meter.bucketWidth p b = 0 <;> simp [charged,Aside.add,Meter.collect,h]

theorem total (bs : List Meter.Bucket) (p : Axis → ℚ) :
    (Aside.step bs p).1 = Meter.tally bs (Meter.series p) := by
  simp only [Aside.step,Aside.assess,Meter.tally,(accumulated _ _ _).1]
  rfl

theorem step_ok (v : Valid u all kept) (hp : ∀ i, u i ≤ (p i:ℝ)) :
    Valid u all (Aside.step kept p).2 := by
  simp only [Aside.step,Aside.assess,(accumulated _ _ _).2,Aside.empty,
     List.reverse_nil,List.nil_append]
  induction v with
  | nil => exact .nil
  | skip b q h e _ ih => exact .skip b q h e ih
  | keep b _ ih =>
    rw [List.filter_cons]
    by_cases h : Meter.bucketWidth (Meter.series p) b = 0
    · simp only [charged,h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte]
      exact .skip b p hp h ih
    · rw [if_pos (show charged (Meter.series p) b = true from decide_eq_true h)]
      exact .keep b ih

end Chart.Tiny.Focus.LatitudeBand.Grid.Side
end
end N18.Interpolation.LabelLaw.Ball
