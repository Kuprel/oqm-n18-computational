import N18.Radial.ChartLatitudeFluxDeltaBase

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

/-- The indices are hints. Coverage of the actual positions of each
    segment is checked separately by `fullCover`. -/
structure SliceIndex where
  start : ℕ
  count : ℕ

def joinStep (a b : FareRow) : FareRow :=
  if b.l ≤ a.r then a.combine b else a

def coverRun : List FareRow → FareRow
  | [] => byHeight DeltaBase.row
  | a :: as => as.foldl joinStep a

def selected (rows : List FareRow) (l : Array SliceIndex) (j : ℕ) :=
  let t := l[j]?.getD ⟨0,1⟩
  coverRun ((rows.drop t.start).take t.count)

theorem coverRun_valid {rows : List FareRow} (h : ∀ r ∈ rows, r.valid) :
    (coverRun rows).valid := by
  have k : ∀ (as : List FareRow) (a : FareRow), a.valid → (∀ r ∈ as, r.valid) →
      (as.foldl joinStep a).valid := by
    intro as
    induction as with
    | nil => simp
    | cons b as ih =>
      intro a ha hs
      rw [List.foldl_cons]
      apply ih _ _ (fun r hr => hs r (List.mem_cons_of_mem _ hr))
      rw [joinStep]
      split
      next e => exact ha.combine (hs b (List.mem_cons_self ..)) e
      exact ha
  cases rows with
  | nil => exact byHeight_valid DeltaBase.done separated
  | cons a as =>
    exact k as a (h a (List.mem_cons_self ..))
      (fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem selected_valid {rows : List FareRow} (h : ∀ r ∈ rows, r.valid)
    (l : Array SliceIndex) (j : ℕ) : (selected rows l j).valid := by
  refine coverRun_valid (fun r hr => h r ?_)
  exact List.mem_of_mem_drop (List.mem_of_mem_take hr)

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
