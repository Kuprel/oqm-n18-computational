import N18.Radial.ChartBalanceRefine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


structure Entry where
  base : Form Interval
  x : Interval
  xx : Interval

def entry (C : Context) (a b : ℚ) (A : Sample Interval) : Entry :=
  ⟨A.bound C ((a+b)/2) (a*b) Interval.zero,A.x,A.xx⟩

namespace Entry

def adjust (V : Entry) (j : ℤ) : Form Interval :=
  let W := point j
  let R := V.base
  ⟨R.a.add (W.mul (V.xx.sub one)), R.b, R.c, R.d.sub ((times 2 W).mul V.x),
    R.e.add W, W⟩

theorem adjust_ok {A : Sample Interval} {s : Sample ℝ} (h : A.Holds s)
    (C : Context) (a b : ℚ) (j : ℤ) :
    ((entry C a b A).adjust j).Holds
      (s.form C (((a:ℝ)+b)/2) ((a:ℝ)*b) (real j)) := by
  have e := h.bound C ((a+b)/2) (a*b) Interval.zero_ok
  rw [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,Rat.cast_mul] at e
  have p := point_ok j
  have q := p.times 2
  rw [Int.cast_ofNat] at q
  have u := e.a.add (p.mul (h.xx.sub one_ok))
  have v := e.d.sub (q.mul h.x)
  have w := e.e.add p
  simp only [Sample.form,zero_mul,mul_zero,add_zero,sub_zero] at u v w
  exact ⟨u,e.b,e.c,v,w,p⟩

end Entry

def levelLo (C : Context) := (coefficient C.low).a
def levelHi (C : Context) := (coefficient C.high).b

theorem level_range {C : Context} {z : ℝ} (hz : z ∈ Icc (C.low:ℝ) C.high) :
    z ∈ Icc (real (levelLo C)) (real (levelHi C)) :=
  ⟨(coefficient_ok C.low).1.trans hz.1,hz.2.trans (coefficient_ok C.high).2⟩

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
