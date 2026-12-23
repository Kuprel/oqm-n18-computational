import N18.Radial.ChartEntry

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed
open Bank Phase N18.Interpolation.LabelLaw.Ball.Offers

def table (D : Inputs) (i j : Axis) := matrixEntry (D.word i.1 j.1) i.2 j.2

theorem table_ok {D : Inputs} {ps : List Patch} {k : Bool} (h : D.test k ps = true)
    (i j : Axis) : (table D i j).Holds ((packed k ps i.1 j.1).eval i.2 j.2) :=
  entry_ok ((Inputs.sound h i.1).2 j.1) _ _

def mix (r x y : Interval) := (((Interval.block 1).sub r).mul x).add (r.mul y)

theorem Interval.Holds.blend {R X Y : Interval} {r x y : ℝ} (hr : R.Holds r)
    (hx : X.Holds x) (hy : Y.Holds y) :
    (mix R X Y).Holds (N18.Interpolation.blend r x y) := by
  have h := Interval.block_ok 1
  rw [Int.cast_one] at h
  exact (((h.sub hr).mul hx).add (hr.mul hy))

def coefficients (D E : Inputs) (R : Interval) (i j : Axis) :=
  mix R (table D i j) (table E i j)

theorem coefficients_ok {D E : Inputs} {ps : List Patch} (h : D.test true lowPairs = true)
    (g : E.test false ps = true) {R : Interval} {r : ℝ} (hr : R.Holds r)
    (i j : Axis) : Bank.both r ps i j ≤ real (coefficients D E R i j).b := by
  rw [both_packed]
  exact (hr.blend (table_ok h i j) (table_ok g i j)).2

def count (D : Inputs) (i : Fin 22) := Interval.pad (D.amount i) 1

theorem count_ok {D : Inputs} {ps : List Patch} {k : Bool} (h : D.test k ps = true)
    (i : Fin 22) : (count D i).Holds (sumInc i ps) := by
  obtain ⟨_,_,ha,hb⟩ := of_decide_eq_true (Inputs.sound h i).1
  apply Interval.pad_ok
  push_cast
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

def amounts (D E : Inputs) (R : Interval) (i : Fin 22) :=
  mix R (count D i) (count E i)

theorem amounts_ok {D E : Inputs} {ps : List Patch} (h : D.test true lowPairs = true)
    (g : E.test false ps = true) {R : Interval} {r : ℝ} (hr : R.Holds r)
    (i : Fin 22) :
    (amounts D E R i).Holds (blend r (sumInc i lowPairs) (sumInc i ps)) :=
  hr.blend (count_ok h i) (count_ok g i)

end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
