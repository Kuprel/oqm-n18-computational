import N18.Radial.ChartReduction

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Interval
open Mesh Phase Real

def one := block 1
def two (x : Interval) := times 2 x
def half (x : Interval) := x.quo 2

theorem one_ok : one.Holds 1 := by
  have h := block_ok 1
  rwa [Int.cast_one] at h

variable {X Y : Interval} {x y : ℝ}

theorem Holds.two (h : X.Holds x) : X.two.Holds (2*x) := by
  have p := h.times 2
  rwa [Int.cast_ofNat] at p

theorem Holds.half (h : X.Holds x) : X.half.Holds (x/2) := by
  have p := h.quo (show (0:ℤ)<2 by decide)
  rwa [Int.cast_ofNat] at p

def clamp (x : Interval) := x.intersect ⟨0,unit⟩

theorem Holds.clamp (h : X.Holds x) (hx : x ∈ Icc (0:ℝ) 1) :
    X.clamp.Holds x := by
  have z : real 0 = 0 := by simp [real]
  have u : real unit = 1 := div_self unit_cast.ne'
  exact h.inter (by simpa only [Holds,z,u] using hx)

def cos2 (x : Interval) := (x.mul x).clamp

theorem cos2_ok {t : ℝ} (h : X.Holds (cos t)) : X.cos2.Holds (cos t^2) := by
  have a : cos t ^ 2 ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,by linarith [sin_sq_add_cos_sq t,sq_nonneg (sin t)]⟩
  rw [sq] at a ⊢
  exact (h.mul h).clamp a

def bern (q : Interval) (i : Fin 3) :=
  let v := one.sub q
  ![v.mul v,(two q).mul v,q.mul q] i

theorem bern_ok (h : X.Holds x) (i : Fin 3) :
    (X.bern i).Holds (![ (1-x)^2, 2*x*(1-x), x^2 ] i) := by
  have v := one_ok.sub h
  simp only [sq]
  fin_cases i
  · exact v.mul v
  · exact h.two.mul v
  · exact h.mul h

def offset (d : Interval) := (((times 3 d).mul d).quo 4)

theorem offset_ok (h : X.Holds x) : X.offset.Holds (3*x^2/4) := by
  have p := ((h.times 3).mul h).quo (show (0:ℤ)<4 by decide)
  rwa [Int.cast_ofNat,Int.cast_ofNat,mul_assoc,← sq] at p

end Chart.Fixed.Interval
end
end N18.Interpolation.LabelLaw.Ball
