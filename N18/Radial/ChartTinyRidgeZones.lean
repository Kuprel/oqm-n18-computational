import N18.Radial.ChartTinyRidgeAngle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (Cell Grid)

variable (J : Cell) (B : Ring)

def low (r : ℚ) := J.base B - 111/100*r
def high (r : ℚ) := J.top B + 111/100*r
def start (r : ℚ) := J.base B - 155/1000*r
def finish (r : ℚ) := J.top B + 155/1000*r

def deep (r : ℚ) := J.base B - 85/1000*r
def light (r : ℚ) := J.top B + 85/1000*r

def active (r : ℚ) (T : Tilt) (R : Frame) :=
  (strip r T B).y R ∈ Icc (J.l:ℝ) J.u

theorem projected {T : Tilt} {r : ℚ} (h : Range T r) {R : Frame} (g : active J B r T R) :
    T.xi R ∈ Icc ((J.base B:ℝ)-77/1000*(r:ℝ)) ((J.top B:ℝ)+77/1000*(r:ℝ)) := by
  have he := strip_eq r T B R
  have hl := shift_nn h.1.1 T B
  have hu : shift r T B ≤ 77/1000*(r:ℝ) := by
    unfold shift
    split
    · linarith only [h.1.1]
    linarith only [mul_le_mul_of_nonneg_right T.bias.2 h.1.1]
  unfold active at g
  rw [he,Ring.y] at g
  cases e : B.pos <;>
    simp only [Cell.base,Cell.top,e,Bool.false_eq_true,if_true,if_false,sign,
      Rat.cast_add,Rat.cast_neg] at g ⊢ <;>
    constructor <;> linarith only [g.1,g.2,hl,hu]

theorem heights {T : Tilt} {r : ℚ} (h : Range T r) {R : Frame} (g : active J B r T R) :
    Hats.height R ∈ Icc (low J B r:ℝ) (high J B r) ∧ (rect T.rot R).1 ≤ high J B r := by
  have hz := abs_le.mp (h.height R)
  have hv := abs_le.mp (h.norm R)
  have hx := projected J B h g
  rw [low,high]
  push_cast
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [hx.1,hx.2,hz.1,hz.2,hv.2,h.1.1]

theorem centres {T : Tilt} {r : ℚ} (h : Range T r) {R : Frame} (g : active J B r T R) :
    T.rot.h * (rect T.rot R).1 ∈ Icc (deep J B r:ℝ) (light J B r) := by
  have v := abs_le.mp (h.center R)
  have hx := projected J B h g
  rw [deep,light]
  push_cast
  constructor <;> linarith only [hx.1,hx.2,v.1,v.2,h.1.1]

theorem stars {T : Tilt} {r : ℚ} (h : Range T r) {R : Frame} (g : active J B r T R) (a : Bool) :
    T.star R a ∈ Icc (start J B r:ℝ) (finish J B r) := by
  have hs := abs_le.mp (h.star R a)
  have hx := projected J B h g
  rw [start,finish]
  push_cast
  constructor <;> linarith only [hx.1,hx.2,hs.1,hs.2,h.1.1]

theorem plus {T : Tilt} {r : ℚ} (h : Range T r) {R : Frame} (g : active J B r T R)
    (hr : 6/5*r ≤ J.base B) (hr' : 0 < r) : T.e R = 1 := by
  rcases sq_eq_one_iff.mp (T.e_sq R) with e|e
  · exact e
  have ht := h.upright
  have hx : 6/5*(r:ℝ) ≤ J.base B := by simpa using (Rat.cast_le.mpr hr : ((6/5*r:ℚ):ℝ) ≤ J.base B)
  have h₃ : (0:ℝ) < r := by exact_mod_cast hr'
  have hξ : 11/10*(r:ℝ) ≤ T.xi R := by linarith only [hx,(projected J B h g).1,h₃]
  have hz := abs_le.mp (h.drift R)
  rw [e] at hz
  have h₀ : 0 ≤ Hats.height R := abs_nonneg _
  linarith only [h₀,hz.2,h₃,mul_le_mul ht hξ (by positivity) T.tilt.1]


end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
