import N18.Radial.ChartTransfer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Phase

theorem cell_symm (k : Bool) (a b c : ℝ) (i j : Slot) : cell k a b c i j = cell k a b c j i := by
  have h : linearSlot i.2 j.2 = linearSlot j.2 i.2 := by
    unfold linearSlot
    ring
  have h' : squareSlot i.2 j.2 = squareSlot j.2 i.2 := by
    unfold squareSlot
    simp only [or_comm,Nat.mul_comm]
  rw [cell,cell,h,h']
  simp only [eq_comm (a:=i.1)]

end Phase

namespace Offers.Patch
open Phase Finset

def reverse (q : Patch) : Patch := {q with u := q.v, v := q.u}

theorem reverse_check {q : Patch} (h : q.check = true) : q.reverse.check = true := by
  simp only [check,reverse,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨h.1.symm,decide_eq_true h.2⟩

def total (q : Patch) : ℝ := q.a+q.b+q.c

theorem full {q : Patch} (h : q.check = true) (k : Bool) (S : Frame) :
    q.evaluate k (coordinates univ) S = q.total*q.u.mass*q.v.weight (zed S) := by
  rw [← q.evaluate_eq k h S MeasurableSet.univ (preimage_univ),
    ← q.line_eq k h,Measure.restrict_univ]
  simp only [density]
  rw [integral_mul_const,angular_mean k _ _ _ S q.u.integrable,q.u.mean (q.checks h).1]
  rfl

theorem opposite (q : Patch) (k : Bool) (S : Frame) :
    (∑ i, q.u.component i S * q.leftValue k i) = q.reverse.evaluate k (coordinates univ) S := by
  simp only [leftValue,slices,preimage_univ,reverse,evaluate,multiply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [cell_symm]
  ring

theorem incidence_eq {q : Patch} (h : q.check = true) (k : Bool) (s b : Bool) (S : Frame) :
    q.incidenceAt k ((S,s),b) =
      (if (s,b)=(true,true) then q.total*q.v.mass*q.u.weight (zed S) else 0) +
      (if (s,b)=(q.straight,q.positive) then q.total*q.u.mass*q.v.weight (zed S) else 0) := by
  rw [incidenceAt]
  congr 1
  · by_cases hs : (s,b)=(true,true)
    · simp only [feature,columnValue,if_pos hs]
      exact (opposite q k S).trans (full (reverse_check h) k S)
    · simp [feature,columnValue,hs]
  · by_cases hs : (s,b)=(q.straight,q.positive)
    · simp only [feature,columnValue,if_pos hs,slices,preimage_univ]
      exact full h k S
    · simp [feature,columnValue,hs]

end Offers.Patch
end
end N18.Interpolation.LabelLaw.Ball
