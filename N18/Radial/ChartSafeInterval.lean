import N18.Radial.ChartNearBounds

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Interval
open Real


def positive (X : Interval) := (Interval.mk (max 1 X.a) X.b).inv

theorem Holds.positive {X : Interval} {x : ℝ} (h : X.Holds x) (hx : 93/100 ≤ x) :
    X.positive.Holds x⁻¹ := by
  have e : real 1 ≤ x := le_trans (by norm_num [real,unit]) hx
  have z : (Interval.mk (max 1 X.a) X.b).Holds x :=
    ⟨by change real (max 1 X.a) ≤ x; rw [real_max]; exact max_le e h.1,h.2⟩
  exact z.inv (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

def zero : Interval := block 0

theorem zero_ok : zero.Holds 0 := by exact_mod_cast block_ok 0

def gate (i j : Box.Pair) (X : Interval) := if i=j then X else zero

theorem Holds.gate {X : Interval} {x : ℝ} (h : X.Holds x) (i j : Box.Pair) :
    (Interval.gate i j X).Holds (if i=j then x else 0) := by
  by_cases e : i = j
  · simpa only [Interval.gate,if_pos e] using h
  · simpa only [Interval.gate,if_neg e] using zero_ok

def segment (X : Interval) : Interval := ⟨0,X.b⟩

theorem Holds.segment {X : Interval} {x t : ℝ} (h : X.Holds x) (ht : t ∈ Icc (0:ℝ) x) :
    X.segment.Holds t := ⟨real_zero.le.trans ht.1,ht.2.trans h.2⟩

end Chart.Fixed.Interval
end
end N18.Interpolation.LabelLaw.Ball
