import N18.Radial.ChartSeriesTable

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


namespace Table
variable {p : Power.P} {A : Table} {X : Interval} {x : ℝ}

def negative (A : Table) (fine : Bool) (X : Interval) :=
  let r := A.neg.query fine X.opp
  if A.odd then r.opp else r

def query (A : Table) (fine : Bool) (X : Interval) :=
  if 0 ≤ X.a then A.pos.query fine X
  else if X.b ≤ 0 then A.negative fine X
  else (A.pos.query fine X).hull (A.negative fine X)

theorem Correct.negative (h : A.Correct p) (fine : Bool) (b : X.Holds x)
    (hx : x ∈ Icc (-1:ℝ) 0) : (A.negative fine X).Holds (Power.val x p) := by
  have hv : -x ∈ Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr hx.2,neg_le.mp hx.1⟩
  have e := Tree.query_ok fine hv b.opp (h _ hv).2
  rw [neg_neg] at e
  simp only [Table.negative,flip] at *
  split
  · next w =>
    rw [if_pos w] at e
    simpa only [neg_neg] using e.opp
  · next w =>
    rw [if_neg w] at e
    exact e

theorem Correct.query (h : A.Correct p) (fine : Bool) (b : X.Holds x)
    (hx : x ∈ Icc (-1:ℝ) 1) : (A.query fine X).Holds (Power.val x p) := by
  have pos (e : 0 ≤ x) : (A.pos.query fine X).Holds (Power.val x p) :=
    Tree.query_ok fine ⟨e,hx.2⟩ b (h _ ⟨e,hx.2⟩).1
  have neg (e : x ≤ 0) := h.negative fine b ⟨hx.1,e⟩
  have z : real 0 = 0 := by simp [real]
  rw [Table.query]
  split
  · next w => exact pos (z.ge.trans ((real_le w).trans b.1))
  · split
    · next w => exact neg (b.2.trans ((real_le w).trans z.le))
    · rcases le_total 0 x with v|v
      · exact (pos v).hull_left _
      · exact (neg v).hull_right _

end Table
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
