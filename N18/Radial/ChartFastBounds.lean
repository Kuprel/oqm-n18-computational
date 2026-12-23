import N18.Radial.ChartFastOpsProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed

namespace Word


@[simp] theorem clamp_ok (x : Word) : x.clamp.interval = x.interval.clamp := by
  rw [clamp,intersect_ok]; rfl

@[simp] theorem half_ok (x : Word) : x.half.interval = x.interval.half := by
  rw [half,pack_ok]; rfl

@[simp] theorem point_ok (n : ℤ) : (point n).interval = Interval.point n :=
  pack_ok _ _

@[simp] theorem sym_ok (x : Word) : x.sym.interval = x.interval.sym := by
  rw [sym,pack_ok]; rfl

@[simp] theorem closer_ok (x y : Word) : (x.closer y).interval = x.interval.closer y.interval := by
  rw [closer,intersect_ok,sym_ok,Interval.closer]

@[simp] theorem near_ok (x y : Word) : (x.near y).interval = x.interval.near y.interval := by
  rw [near,intersect_ok,add_ok,sym_ok,sym_ok,one_ok,Interval.near,Interval.extend]

@[simp] theorem flip_ok (x : Word) (s : Bool) : (x.flip s).interval = x.interval.flip s := by
  cases s <;> simp [flip,Interval.flip]

@[simp] theorem positive_ok (x : Word) : x.positive.interval = x.interval.positive := by
  rw [positive,pack_ok]; rfl

@[simp] theorem sqrt0_ok (x : Word) : x.sqrt0.interval = x.interval.sqrt0 := by
  rw [sqrt0,pack_ok]; rfl

@[simp] theorem normal_ok (x : Word) : x.normal.interval = x.interval.normal := by
  rw [normal,clamp_ok,sqrt0_ok,sub_ok,one_ok,prod_ok,Interval.normal]

@[simp] theorem spans_ok (x : Word) : x.spans = true ↔
    x.interval.a ≤ 0 ∧ N18.Interpolation.LabelLaw.Ball.Chart.Fixed.unit ≤ x.interval.b := by
  rw [spans]
  split
  · rename_i h
    rw [read_ok h]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Int64.le_iff_toInt_le]
    rfl
  · simp only [Bool.and_eq_true,decide_eq_true_eq]
    rfl

@[simp] theorem left_ok (x : Word) : x.goesLeft = true ↔
    x.interval.b ≤ N18.Interpolation.LabelLaw.Ball.Chart.Fixed.unit := by
  rw [goesLeft]
  split
  · rename_i h
    rw [read_ok h,decide_eq_true_eq,Int64.le_iff_toInt_le]
    rfl
  · rw [decide_eq_true_eq]
    rfl

@[simp] theorem right_ok (x : Word) : x.goesRight = true ↔
    N18.Interpolation.LabelLaw.Ball.Chart.Fixed.unit ≤ x.interval.a := by
  rw [goesRight]
  split
  · rename_i h
    rw [read_ok h,decide_eq_true_eq,Int64.le_iff_toInt_le]
    rfl
  · rw [decide_eq_true_eq]
    rfl

end Word
end N18.Radial.Fast
