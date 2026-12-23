import N18.Radial.ChartBalanceBezier

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


structure Arc (α : Type) where
  lo : α
  mid : α
  hi : α

abbrev SeriesData := List Interval

def control (p : SeriesData) : Arc Interval :=
  let a := p.headD Interval.zero
  let b := p.tail.headD Interval.zero
  let c := evaluate full p.tail.tail
  ⟨a,a.add b.half,(a.add b).add c⟩

def Arc.Fits (A : Arc Interval) (x y : ℝ) :=
  ∃ a b c, A.lo.Holds a ∧ A.mid.Holds b ∧ A.hi.Holds c ∧ y = bez x a b c

theorem step_value {p : SeriesData} {x y : ℝ} (h : Fixed.Series.Covers p x y) :
    ∃ a b, (p.headD Interval.zero).Holds a ∧ Fixed.Series.Covers p.tail x b ∧ y = a+x*b := by
  cases p with
  | nil =>
    change y = 0 at h
    exact ⟨0,0,Interval.zero_ok,rfl,by rw [h]; ring⟩
  | cons a p => exact h

theorem control_ok {p : SeriesData} {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (h : Fixed.Series.Covers p x y) : (control p).Fits x y := by
  obtain ⟨a,d,ha,hd,rfl⟩ := step_value h
  obtain ⟨b,c,hb,hc,rfl⟩ := step_value hd
  exact ⟨_,_,_,ha,ha.add hb.half,(ha.add hb).add (evaluate_ok (full_ok hx) hc),
    (bez_value _ _ _ _).symm⟩

def view (p : SeriesData) : Arc Interval :=
  let a := control p
  ⟨a.lo.quo guardBits,a.mid.quo guardBits,a.hi.quo guardBits⟩

def Represents (p : SeriesData) (t y : ℝ) :=
  Fixed.Series.Covers p t (guardBits*y)

theorem view_ok {p : SeriesData} {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (h : Represents p x y) : (view p).Fits x y := by
  have k : 0 < guardBits := by decide
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := control_ok hx h
  refine ⟨_,_,_,ha.quo k,hb.quo k,hc.quo k,?_⟩
  have u : (guardBits:ℝ) ≠ 0 := by exact_mod_cast k.ne'
  apply mul_left_cancel₀ u
  rw [e,bez_scale,mul_div_cancel₀ _ u,mul_div_cancel₀ _ u,mul_div_cancel₀ _ u]

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
