import N18.Radial.ChartMidMeridianPactTrim

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


open Pact
open Quick

variable {g : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
  {u v : Axis → ℝ} {p : Axis → ℚ} {zs : List Patch}

def sumCost (f p : Axis → ℚ) (xs : List Piece) :=
  (xs.map (expense (Meter.series f) (Meter.series p))).sum

theorem folded (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hv : ∀ i, Tiny.partner i → v i = 0) (hp : ∀ i, u i ≤ (p i:ℝ))
    (hg : ∀ B ∈ zs, B.Good) (f : Axis → ℚ) :
    Major (unionOf Q v u zs) (bill mark (fun j => (f j:ℝ)))
      (Meter.decode (sumCost f p (zs.map (piece g r))):ℝ) := by
  induction zs with
  | nil =>
    simpa [unionOf,sumCost,Details.decode_zero] using
      (Major.empty (F:=bill mark (fun j => (f j:ℝ))))
  | cons B bs ih =>
    have e : unionOf Q v u (B :: bs) = domain Q v u B ∪ unionOf Q v u bs := by
      ext x
      simp [unionOf,or_and_right,exists_or]
    rw [e]
    have a := charged h k hv hp f B (hg B (List.mem_cons_self ..))
    have b := ih (fun D hd => hg D (List.mem_cons_of_mem _ hd))
    simpa only [sumCost,List.map_cons,List.sum_cons,Details.decode_add,Rat.cast_add] using a.union b

theorem costs_eq (f p : Axis → ℚ) (xs : List Piece) (acc : ℤ) :
    expenses (xs.map (premium (Bill.ready (Meter.series f))))
      ((xs.map Prod.fst).map (Coupon.width (Coupon.ready (Meter.series p)))) acc =
      acc + sumCost f p xs := by
  induction xs generalizing acc with
  | nil => simp [expenses,sumCost]
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,expenses,ih]
    simp only [sumCost,List.map_cons,List.sum_cons,expense,add_assoc]

theorem invoice (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hv : ∀ i, Tiny.partner i → v i = 0) (hp : ∀ i, u i ≤ (p i:ℝ))
    (hg : ∀ B ∈ zs, B.Good) (hs : Safe Q v u zs)
    (U : TinyNative.Cells) (i : Axis) (hi : 0 < i.1.val ∧ i.1.val < 9) :
    let s := Pact.ledger U (zs.map (piece g r))
    Major (sublevel (remaining Q.T) (Q.residual v) u) (bill mark (fun j => (U i j:ℝ)))
      (Meter.decode (expenses (s.premiums.get i) (Pact.widths s p) 0):ℝ) := by
  simp only [Pact.widths,Pact.ledger,Pole.Native.get_eq,Pact.stamp,if_pos hi,costs_eq,zero_add]
  exact hs _ _ (folded h k hv hp hg _)

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
end
end N18.Interpolation.LabelLaw.Ball
