import N18.Radial.ChartCheckedLatitude

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

abbrev Cache24 (A : Type) := Fast.Two (Fast.Cache 4 (Fast.Cache 3 A))

namespace Cache24
variable {A : Type}

@[noinline] def record (f : Index → A) : Cache24 A :=
  Fast.save2 fun b => Fast.cache fun i => Fast.cache fun j => f (b,i,j)

def read (v : Cache24 A) (i : Index) := ((v.get i.1).get i.2.1).get i.2.2

@[simp] theorem read_record (f : Index → A) (i : Index) :
    read (record f) i = f i := by simp [read,record]

end Cache24

abbrev Metric := Cache24 (Cache24 Interval)

def matrix (B : Index → Wave) : Metric :=
  let v := Cache24.record B
  Cache24.record fun i => Cache24.record fun j =>
    Fixed.Series.coefficient (gram (Cache24.read v i) (Cache24.read v j))

def entry (M : Metric) (i j : Index) := Cache24.read (Cache24.read M i) j

theorem entry_ok (B : Index → Wave) (i j : Index) :
    (entry (matrix B) i j).Holds (gram (B i) (B j)) := by
  simp only [entry,matrix,Cache24.read_record]
  exact Fixed.Series.coefficient_ok _

def lengthBound (a : ℤ) := Fixed.root (max 0 a) + 1

theorem lengthBound_pos (a : ℤ) : 0 < real (lengthBound a) := by
  have hp : 0 ≤ Fixed.root (max 0 a) := Int.natCast_nonneg _
  exact div_pos (Int.cast_pos.mpr (show 0 < lengthBound a by unfold lengthBound;omega)) unit_cast

theorem lengthBound_ok (a : ℤ) : real a ≤ real (lengthBound a) ^ 2 := by
  refine (real_le (le_max_right 0 a)).trans ?_
  exact (Real.sqrt_le_iff.mp (root_ok (a := max 0 a) (le_max_left _ _)).2).2

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
