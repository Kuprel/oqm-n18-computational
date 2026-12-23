import N18.Radial.ChartFastOps
import N18.Radial.ChartFastInterval

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed

namespace Word


@[simp] theorem a_ok (x : Word) : x.a = x.interval.a := rfl
@[simp] theorem b_ok (x : Word) : x.b = x.interval.b := rfl
@[simp] theorem zero_ok : zero.interval = Interval.block 0 := by
  simp [zero,interval,read,Interval.block]
@[simp] theorem one_ok : one.interval = Interval.one := by
  rw [Interval.one,Interval.block,one_mul]
  rfl

theorem read_ok {x : Word} (h : x.raw.isNone = true) :
    x.interval = ⟨x.lo.toInt,x.hi.toInt⟩ := by
  simp only [interval,read,Option.isNone_iff_eq_none.mp h]

theorem isZero_ok {x : Word} (h : x.isZero = true) : x.interval = ⟨0,0⟩ := by
  simp only [isZero,Bool.and_eq_true,beq_iff_eq] at h
  rw [read_ok h.1.1,h.1.2,h.2]
  rfl

@[simp] theorem prod_ok (x y : Word) : (x.prod y).interval = x.interval.mul y.interval := by
  rw [prod]
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rw [isZero_ok h]
      simp [zero_ok,Interval.block,Interval.mul,down,up]
    · rw [isZero_ok h]
      simp [zero_ok,Interval.block,Interval.mul,down,up]
  · exact mul_ok x y

@[simp] theorem sub_ok (x y : Word) : (x.sub y).interval = x.interval.sub y.interval := by
  rw [sub,add_ok,opp_ok,Interval.sub]

theorem i64_max (x y : Int64) : (max x y).toInt = max x.toInt y.toInt := by
  change (if x ≤ y then y else x).toInt = _
  simp only [Int64.le_iff_toInt_le,max_def]
  split <;> rfl

@[simp] theorem hull_ok (x y : Word) : (x.hull y).interval = x.interval.hull y.interval := by
  rw [hull]
  split
  · rename_i h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [read_ok u,read_ok v]
    exact congrArg₂ Interval.mk (i64_min _ _) (i64_max _ _)
  · rw [pack_ok]
    rfl

@[simp] theorem intersect_ok (x y : Word) :
    (x.intersect y).interval = x.interval.intersect y.interval := by
  rw [intersect]
  split
  · rename_i h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [read_ok u,read_ok v]
    exact congrArg₂ Interval.mk (i64_max _ _) (i64_min _ _)
  · rw [pack_ok]
    rfl

@[simp] theorem scale_ok (x : Word) (n : ℤ) : (scale n x).interval = Interval.times n x.interval := by
  rw [scale,pack_ok]
  rfl

@[simp] theorem two_ok (x : Word) : x.two.interval = x.interval.two := by
  rw [two,Interval.two]
  split
  · rename_i h
    obtain ⟨a,b,e⟩ := usable_ok h
    rw [e]
    simp only [interval,read,i64_min,i64_max,light_add a a,light_add b b,Interval.times,two_mul]
  · exact scale_ok _ _

end Word
end N18.Radial.Fast
