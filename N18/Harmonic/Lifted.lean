import N18.Harmonic.Meridian
/-!
# A law independent of the input

Each correlation is an inner product of the two planar phases.
Both are unchanged by a change of angular origin. In particular
the following kernel may always be evaluated in the east frame.
-/
noncomputable section
namespace N18.Harmonic
open Radial

theorem disk_inner {a b c d : ℝ} (h : a^2+b^2 ≤ 1) (g : c^2+d^2 ≤ 1) :
    |a*c+b*d| ≤ 1 := by
  rw [abs_le]
  constructor
  · nlinarith only [h,g,sq_nonneg (a+c),sq_nonneg (b+d)]
  · nlinarith only [h,g,sq_nonneg (a-c),sq_nonneg (b-d)]

namespace Az
variable (A : Az)

def phaseOne (x y : E) := A.cs x*A.cs y + A.sn x*A.sn y
def phaseTwo (x y : E) := A.wave x*A.wave y + A.cross x*A.cross y
def modeOne (m : Bool) (x y : E) := A.phaseOne x y / dil m ^ 2
def modeTwo (m : Bool) (x y : E) := if m then A.phaseTwo x y / dil m ^ 2 else 0

theorem azimuth (x : E) :
    A.cs x = A.a * east.cs x + A.b * east.sn x ∧
    A.sn x = -A.b * east.cs x + A.a * east.sn x := by
  simp only [cs,sn,lin2,east,ortho]
  constructor <;> ring

theorem phase_one (x y : E) : A.phaseOne x y = east.phaseOne x y := by
  rw [phaseOne,phaseOne,(A.azimuth x).1,(A.azimuth x).2,(A.azimuth y).1,(A.azimuth y).2]
  linear_combination (east.cs x*east.cs y+east.sn x*east.sn y)*A.unit

theorem second_eq (x y : E) :
    A.phaseTwo x y = 2*A.phaseOne x y^2-A.phaseOne x x*A.phaseOne y y := by
  unfold phaseTwo wave cross phaseOne
  ring

theorem phase_two (x y : E) : A.phaseTwo x y = east.phaseTwo x y := by
  rw [second_eq,second_eq,A.phase_one,A.phase_one,A.phase_one]

theorem divide_bound (m : Bool) {t : ℝ} (h : |t| ≤ 1) : |t/dil m^2| ≤ 1 := by
  have hl := dil_lower m
  have hp := sq_pos_of_pos (dil_pos m)
  rw [abs_div,abs_of_pos hp,div_le_one hp]
  nlinarith only [h,hl]

theorem one_bound (m : Bool) (x y : E) : |A.modeOne m x y| ≤ 1 :=
  divide_bound m (disk_inner (A.disk x) (A.disk y))

theorem two_bound (m : Bool) (x y : E) : |A.modeTwo m x y| ≤ 1 := by
  unfold modeTwo
  split
  · exact divide_bound m (disk_inner (A.second_norm x) (A.second_norm y))
  · norm_num

theorem one_even (m : Bool) (x y : E) :
    A.modeOne m (A.meridian x) (A.meridian y) = A.modeOne m x y := by
  simp only [modeOne,phaseOne,meridian_cs,meridian_sn,neg_mul_neg]

theorem two_even (m : Bool) (x y : E) :
    A.modeTwo m (A.meridian x) (A.meridian y) = A.modeTwo m x y := by
  simp only [modeTwo,phaseTwo,meridian_wave,meridian_cross,neg_mul_neg]

theorem avg_one (m : Bool) (x y : E) :
    (A.modeOne m x y+A.modeOne m x (A.meridian y))/2 = A.X m x*A.X m y := by
  simp only [modeOne,phaseOne,meridian_cs,meridian_sn,X,ax]
  ring

theorem avg_two (m : Bool) (x y : E) :
    (A.modeTwo m x y+A.modeTwo m x (A.meridian y))/2 = A.V m x*A.V m y := by
  simp only [modeTwo,phaseTwo,meridian_wave,meridian_cross,V]
  split <;> ring
end Az

def Law.kernel (l : Law) (m j : Bool) (z : E × E) :=
  l.surface j z.1 z.2 (east.modeOne m z.1 z.2) (east.modeTwo m z.1 z.2)

theorem Law.kernel_nn (l : Law) (m j : Bool) (z : E × E) : 0 ≤ l.kernel m j z :=
  l.surface_nn j _ _ (east.one_bound ..) (east.two_bound ..)

theorem Law.in_frame (l : Law) (m j : Bool) (A : Az) (x y : E) :
    l.kernel m j (x,y) = l.surface j x y (A.modeOne m x y) (A.modeTwo m x y) := by
  simp only [kernel,Az.modeOne,Az.modeTwo,A.phase_one,A.phase_two]

theorem Law.even (l : Law) (m j : Bool) (A : Az) (x y : E) :
    l.kernel m j (A.meridian x,A.meridian y) = l.kernel m j (x,y) := by
  rw [l.in_frame m j A,l.in_frame m j A,A.one_even,A.two_even]
  simp only [surface,A.meridian_shell]

theorem Law.fold_eq (l : Law) (m j : Bool) (A : Az) (x y : E) :
    l.kernel m j (x,y) + l.kernel m j (x,A.meridian y) =
      2*joint (l.full j) (A.vec m x) (A.vec m y) := by
  rw [l.in_frame m j A,l.in_frame m j A,← l.surface_eq]
  simp only [surface,A.meridian_shell,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun k => Fintype.sum_congr _ _ fun t => ?_
  rw [← mul_add,l.value_avg,A.avg_one,A.avg_two]
  ring

#print axioms Law.kernel_nn
#print axioms Law.fold_eq
end N18.Harmonic
