import N18.Radial.ChartFixed

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed

structure Interval where
  a : ℤ
  b : ℤ

namespace Interval

def Holds (X : Interval) (x : ℝ) := x ∈ Icc (real X.a) (real X.b)

def block (n : ℤ) : Interval := ⟨n*unit,n*unit⟩

def ratio (n d : ℤ) : Interval := ⟨down (n*unit) d,up (n*unit) d⟩

def opp (X : Interval) : Interval := ⟨-X.b,-X.a⟩

def add (X Y : Interval) : Interval := ⟨X.a + Y.a,X.b + Y.b⟩

def sub (X Y : Interval) : Interval := X.add Y.opp

def intersect (X Y : Interval) : Interval := ⟨max X.a Y.a,min X.b Y.b⟩

def hull (X Y : Interval) : Interval := ⟨min X.a Y.a,max X.b Y.b⟩

def pad (n e : ℤ) : Interval := ⟨down (n-e) 65536,up (n+e) 65536⟩

theorem block_ok (n : ℤ) : (block n).Holds n := by
  simp [block,Holds,real_unit]

theorem ratio_ok (n : ℤ) {d : ℤ} (h : 0 < d) : (ratio n d).Holds ((n:ℝ)/d) := by
  have hd : (0:ℝ) < d := by exact_mod_cast h
  have a := down_le (n*unit) h
  have b := le_up (n*unit) h
  rw [Int.cast_mul] at a b
  exact ⟨(div_le_div_iff₀ unit_cast hd).mpr a,(div_le_div_iff₀ hd unit_cast).mpr b⟩

theorem pad_ok {n e : ℤ} {x : ℝ}
    (h : (n:ℝ)-e ≤ x*144115188075855872 ∧ x*144115188075855872 ≤ (n:ℝ)+e) :
    (pad n e).Holds x := by
  have a := down_le (n-e) (show (0:ℤ) < 65536 by decide)
  have b := le_up (n+e) (show (0:ℤ) < 65536 by decide)
  rw [Int.cast_sub] at a
  rw [Int.cast_add] at b
  norm_num only [Int.cast_ofNat] at a b
  simp only [Holds,mem_Icc,pad,real,unit,Int.cast_ofNat]
  constructor <;> linarith only [h.1,h.2,a,b]

variable {X Y : Interval} {x y : ℝ}

theorem Holds.opp (h : X.Holds x) : X.opp.Holds (-x) := by
  simp only [Holds,Interval.opp,mem_Icc,real_neg,neg_le_neg_iff]
  exact ⟨h.2,h.1⟩

theorem Holds.add (h : X.Holds x) (g : Y.Holds y) : (X.add Y).Holds (x+y) := by
  simp only [Holds,Interval.add,mem_Icc,real_add]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

theorem Holds.sub (h : X.Holds x) (g : Y.Holds y) : (X.sub Y).Holds (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.opp

theorem Holds.inter (h : X.Holds x) (g : Y.Holds x) : (X.intersect Y).Holds x := by
  refine ⟨?_,?_⟩
  · change real (max X.a Y.a) ≤ x
    rcases le_total X.a Y.a with e|e
    · rw [max_eq_right e]; exact g.1
    · rw [max_eq_left e]; exact h.1
  · change x ≤ real (min X.b Y.b)
    rcases le_total X.b Y.b with e|e
    · rw [min_eq_left e]; exact h.2
    · rw [min_eq_right e]; exact g.2

theorem Holds.hull_left (h : X.Holds x) (Y : Interval) : (X.hull Y).Holds x :=
  ⟨(real_le (min_le_left _ _)).trans h.1,h.2.trans (real_le (le_max_left _ _))⟩

theorem Holds.hull_right (h : Y.Holds y) (X : Interval) : (X.hull Y).Holds y :=
  ⟨(real_le (min_le_right _ _)).trans h.1,h.2.trans (real_le (le_max_right _ _))⟩

end Interval
end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
