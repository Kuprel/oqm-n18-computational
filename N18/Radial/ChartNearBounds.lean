import N18.Radial.ChartOffset

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Interval
open Real


def sym (X : Interval) : Interval := ⟨-X.b,X.b⟩
def extend (X R : Interval) := X.add R.sym
def near (X R : Interval) := (X.extend R).intersect one.sym
def closer (X R : Interval) := X.intersect R.sym
def normal (X : Interval) := (one.sub (X.mul X)).sqrt0.clamp
def flip (b : Bool) (X : Interval) := if b then X else X.opp

variable {X R : Interval} {x r y : ℝ}

theorem Holds.sym (h : R.Holds r) (e : |x| ≤ r) : R.sym.Holds x := by
  simp only [Interval.sym,Holds,mem_Icc,real_neg]
  exact abs_le.mp (e.trans h.2)

theorem Holds.extend (h : X.Holds x) (g : R.Holds r) (e : |y-x| ≤ r) :
    (X.extend R).Holds y := by
  have k := h.add (g.sym e)
  rw [show x+(y-x)=y by ring] at k
  exact k

theorem Holds.near (h : X.Holds x) (g : R.Holds r) (e : |y-x| ≤ r) (hy : |y| ≤ 1) :
    (X.near R).Holds y :=
  (h.extend g e).inter (one_ok.sym hy)

theorem Holds.closer (h : X.Holds x) (g : R.Holds r) (e : |x| ≤ r) :
    (X.closer R).Holds x := h.inter (g.sym e)

theorem Holds.normal (h : X.Holds x) (hx : |x| ≤ 1) :
    X.normal.Holds (√(1-x^2)) := by
  have l : 0 ≤ 1-x^2 := by
    have k := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at k
    linarith only [k]
  have b := one_ok.sub (h.mul h)
  rw [← pow_two] at b
  exact (b.sqrt0 l).clamp ⟨Real.sqrt_nonneg _,
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [sq_nonneg x]⟩⟩

theorem Holds.flip (h : X.Holds x) (b : Bool) : (X.flip b).Holds (sign b*x) := by
  cases b
  · simpa only [sign,Interval.flip,Bool.false_eq_true,if_false,neg_one_mul] using h.opp
  · simpa only [sign,Interval.flip,if_true,one_mul] using h

end Chart.Fixed.Interval
end
end N18.Interpolation.LabelLaw.Ball
