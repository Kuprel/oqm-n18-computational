import N18.Radial.ChartTwinGrow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


namespace Twin

def schedule : List Cut :=
  [.pair,.pair,.pair,.pair,.scale,.scale] ++
    (List.replicate 10 [Cut.pair,.latitude,.scale]).flatten

def extraTest (C : Context) :=
  let test := grow C (tables C) schedule full ⟨levelLo C,levelHi C⟩ full
  test full && test full.opp

theorem extraTest_ok {C : Context} (e : C.restricted = true)
    (s : C.s = false) (a : extraTest C = true) : C.Two := by
  intro k hk z hz t x r y u hx hy px py ho hw
  have p := Context.pairing e hk hz hx ho hw
  have w : Instance C k z t x r y u := ⟨s,hx,hy,px,py,p⟩
  have h : full.Holds x := full_ok ⟨p.nonneg,(abs_le.mp hx.coord).2⟩
  obtain ⟨l,m⟩ := (Bool.and_eq_true _ _).mp a
  have hz' : (Interval.mk (levelLo C) (levelHi C)).Holds z := level_range hz
  suffices g : (C.margin:ℝ) ≤ surplus C x r y u k z t from le_sub_iff_add_le'.mp g
  rcases le_total 0 y with v|v
  · exact grow_ok w (full_ok hk) hz' h (full_ok ⟨v,(abs_le.mp hy.coord).2⟩) l
  · have q := (full_ok (show -y ∈ Icc (0:ℝ) 1 from
      ⟨neg_nonneg.mpr v,by linarith only [(abs_le.mp hy.coord).1]⟩)).opp
    rw [neg_neg] at q
    exact grow_ok w (full_ok hk) hz' h q m

end Twin
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
