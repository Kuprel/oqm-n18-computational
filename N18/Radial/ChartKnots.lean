import N18.Radial.ChartTicks

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Circle
open Bank Real

def alpha : Fin 22 → ℤ :=
  ![0, 7353064497541568, 13711620414359642, 22428279708463773,
    33445918913968742, 51531426852364068, 83927531669106427, 136066659647658315,
    226375608064910088, 0, 24131811429686341, 48975660121098385,
    75458536021636696, 105164838421302755, 141969425816272920, 226375608064910088,
    0, 75458536021636696, 226375608064910088, 0,
    75458536021636696, 226375608064910088]

def height : Fin 22 → ℕ :=
  ![0, 7349874591868649, 13690942867206308, 22337854151757660,
    33146493257446851, 50440315826549555, 79263353441720730, 116733302341443256,
    144115188075855872, 0, 24019198012642645, 48038396025285291,
    72057594037927936, 96076792050570581, 120095990063213227, 144115188075855872,
    0, 72057594037927936, 144115188075855872, 0,
    72057594037927936, 144115188075855872]

def correct (i : Fin 22) :=
  close57 (height i) (catalogue i).m && valid (alpha i) (catalogue i).m &&
    decide ((catalogue i).m ≤ 1)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem knots : ∀ i, correct i = true := by native_decide

theorem alpha_ok (i : Fin 22) :
    captures (alpha i) 1 (arcsin (catalogue i).m) :=
  valid_ok ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (knots i)).1).2

def level (i : Fin 22) := (Interval.pad (height i) 1).intersect ⟨0,unit⟩

theorem level_ok (i : Fin 22) : (level i).Holds (catalogue i).m := by
  have h := knots i
  simp only [correct,close57,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,_,ha,hb⟩,_⟩,hy⟩ := h
  apply Interval.Holds.inter
  · apply Interval.pad_ok
    push_cast
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  · have z : real 0 = 0 := by simp [real]
    have e : real unit = 1 := div_self unit_cast.ne'
    simp only [Interval.Holds,mem_Icc,z,e]
    exact ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩

end Chart.Fixed.Circle
end
end N18.Interpolation.LabelLaw.Ball
