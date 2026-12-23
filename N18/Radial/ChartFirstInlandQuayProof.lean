import N18.Radial.ChartFirstInlandQuaySteps

namespace N18.Radial.TinyNative.Delta.Quay
open Rank Sweep

set_option maxHeartbeats 650000

theorem rate_eq (l h v : ℤ) (e : Tide.Table) :
    rate l h v e = Tide.rate l h v e := by
  rw [rate]
  split
  · next t =>
    obtain ⟨hl,rfl,hv⟩ := t
    rw [Tide.rate,if_neg hl.ne']
    exact amount_eq hl hv e.stable
  rfl

theorem passed_eq (v : Vec) (M : Model) (w a : Values) (gs : Shelf Tide.Table)
    (l : ℤ) (s : Segment) :
    passed v M w a gs l s = Midpoint.Fast.passed v M w a gs l s := by
  have h : marks = Tide.marks := by
    funext v M w a gs l s
    simp only [marks,Tide.marks,raw,Tide.raw,rate_eq]
  rw [passed,Midpoint.Fast.passed,h]

theorem covers_eq (v : Vec) (M : Model) (w a : Values) (gs : Shelf Tide.Table)
    (l : ℤ) (ss : List Segment) :
    covers v M w a gs l ss = Midpoint.Fast.covers v M w a gs l ss := by
  induction ss generalizing l with
  | nil => rfl
  | cons s ss ih => rw [covers,Midpoint.Fast.covers,passed_eq,ih]

theorem certify_eq (U : Cells) (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data)
    (ss : List Segment) :
    certify U v M w a es ss = Midpoint.Fast.certify U v M w a es ss := by
  rw [certify,Midpoint.Fast.certify,covers_eq]

end N18.Radial.TinyNative.Delta.Quay
