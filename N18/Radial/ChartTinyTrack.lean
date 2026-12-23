import N18.Radial.ChartTinyTilted

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole

structure Cell where
  l : ℚ
  u : ℚ

namespace Cell
variable (J : Cell) (B : Ring)

def base := B.C.root + if B.pos then J.l else -J.u
def top := B.C.root + if B.pos then J.u else -J.l
def low := J.base B - 33/4000
def high := J.top B + 33/4000
def start := J.base B - 1/1000000
def finish := J.top B + 1/1000000

def deep := J.base B - 1/25000
def light := J.top B + 1/25000

def flag : Bool := if B.pos then B.C.direction B.b else !(B.C.direction B.b)

theorem flag_eq : sign (flag B) = sign B.b * B.C.polarity * sign B.pos := by
  cases B with
  | mk C b e => cases C <;> cases b <;> cases e <;> norm_num [flag,Circle.direction,Circle.polarity,sign] <;> decide

def active (T : Tilt) (R : Frame) :=
  (strip T B).y R ∈ Icc (J.l:ℝ) J.u

theorem projected {T : Tilt} (h : Near T) {R : Frame} (g : J.active B T R) :
    T.xi R ∈ Icc ((J.base B:ℝ)-1/50000000) ((J.top B:ℝ)+1/50000000) := by
  have he := strip_eq T B R
  have hl := shift_nn T B
  have hu : shift T B ≤ 1/50000000 := by
    unfold shift
    split
    · norm_num
    linarith only [h.2]
  unfold active at g
  rw [he,Ring.y] at g
  cases e : B.pos <;>
    simp only [base,top,e,Bool.false_eq_true,if_true,if_false,sign,
      Rat.cast_add,Rat.cast_neg] at g ⊢ <;>
    constructor <;> linarith only [g.1,g.2,hl,hu]

theorem heights {T : Tilt} (h : Near T) {R : Frame} (g : J.active B T R) :
    Hats.height R ∈ Icc (J.low B:ℝ) (J.high B) ∧ (rect T.rot R).1 ≤ J.high B := by
  have hz := abs_le.mp (h.height R)
  have hv := abs_le.mp (h.norm R)
  have hx := J.projected B h g
  rw [low,high]
  push_cast
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [hx.1,hx.2,hz.1,hz.2,hv.2]

theorem centres {T : Tilt} (h : Near T) {R : Frame} (g : J.active B T R) :
    T.rot.h * (rect T.rot R).1 ∈ Icc (J.deep B:ℝ) (J.light B) := by
  have v := abs_le.mp (h.center R)
  have hx := J.projected B h g
  rw [deep,light]
  push_cast
  constructor <;> linarith only [hx.1,hx.2,v.1,v.2]

theorem stars {T : Tilt} (h : Near T) {R : Frame} (g : J.active B T R) (a : Bool) :
    T.star R a ∈ Icc (J.start B:ℝ) (J.finish B) := by
  have hs := abs_le.mp (h.star R a)
  have hx := J.projected B h g
  rw [start,finish]
  push_cast
  constructor <;> linarith only [hx.1,hx.2,hs.1,hs.2]

theorem plus {T : Tilt} (h : Near T) {R : Frame} (g : J.active B T R)
    (hr : 9/1000 ≤ J.base B) : T.e R = 1 := by
  rcases sq_eq_one_iff.mp (T.e_sq R) with e|e
  · exact e
  have ht : 999967/1000000 ≤ T.t := h.1
  have hx : (9:ℝ)/1000 ≤ J.base B := by simpa using (Rat.cast_le.mpr hr : ((9/1000:ℚ):ℝ) ≤ J.base B)
  have hξ : 89/10000 ≤ T.xi R := by linarith only [hx,(J.projected B h g).1]
  have hz := abs_le.mp (h.drift R)
  rw [e] at hz
  have h₀ : 0 ≤ Hats.height R := abs_nonneg _
  linarith only [h₀,hz.2,mul_le_mul ht hξ (by norm_num) T.tilt.1]

end Cell

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
