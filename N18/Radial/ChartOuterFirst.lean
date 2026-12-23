import N18.Radial.ChartCurvatureRanges

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Pay Series N18.Interpolation.LabelLaw.Ball.Offers


namespace OuterMain
theorem caps {B : Block} (h : inside B false 0 990000 60000 70000 = true)
    (knots : B.c₀::B.cs = [60000,62000,64000,66000,68000,70000]) :
    Envelope B wide (7/100) (516/100) (271/100) := by
  have g : forRegion B false 0 990000 60000 70000 Records.low Records.outer
      (7/100) (516/100) (271/100) := by
    refine of_bounds h ?_ ?_
    · have u := bound_of (m:=false) (d:=7/100) (K:=516/100) (i:=60000) (j:=70000)
        (a:=0) (b:=990000) bias (by norm_num [Fits,config,resolution])
      simpa only [Rat.cast_div,Rat.cast_ofNat] using u
    · intro c hc
      have v : resolution c ∈ endpoints := by
        rw [knots] at hc
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [resolution,endpoints]
      have u := bound_of (m:=true) (d:=7/100) (K:=271/100) (i:=c) (j:=c)
        (a:=0) (b:=990000) (angle v) (by norm_num [Fits,along,config,resolution])
      simpa only [Rat.cast_div,Rat.cast_ofNat] using u
  exact g.envelope regular_matches Box.wide_match (by norm_num) (by norm_num) (by norm_num)

end OuterMain


namespace OuterPole
theorem caps {B : Block} (h : inside B true 990000 1000000 60000 70000 = true)
    (knots : B.c₀::B.cs = [60000,62000,64000,66000,68000,70000]) :
    Envelope B wide (7/100) (92/100) (265/100) := by
  have g : forRegion B true 990000 1000000 60000 70000 Records.polar Records.outer
      (7/100) (92/100) (265/100) := by
    refine of_bounds h ?_ ?_
    · have u := bound_of (m:=false) (d:=7/100) (K:=92/100) (i:=60000) (j:=70000)
        (a:=990000) (b:=1000000) bias (by norm_num [Fits,config,resolution])
      simpa only [Rat.cast_div,Rat.cast_ofNat] using u
    · intro c hc
      have v : resolution c ∈ endpoints := by
        rw [knots] at hc
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [resolution,endpoints]
      have u := bound_of (m:=true) (d:=7/100) (K:=265/100) (i:=c) (j:=c)
        (a:=990000) (b:=1000000) (angle v) (by norm_num [Fits,along,config,resolution])
      simpa only [Rat.cast_div,Rat.cast_ofNat] using u
  exact g.envelope polar_matches Box.wide_match (by norm_num) (by norm_num) (by norm_num)

end OuterPole

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def OuterFirst : Prop :=
  First wide (7/100) outerPairs outerFirst_0 (516/100) (271/100) ∧
  First wide (7/100) outerPairs outerFirst_1 (516/100) (271/100) ∧
  First wide (7/100) outerPairs outerFirst_2 (92/100) (265/100) ∧
  First wide (7/100) outerPairs outerFirst_3 (92/100) (265/100)

theorem OuterFirst.margins (h : OuterFirst) :
    Margins outerFirst wide (7/100) outerPairs (27/2000) (9/200) := by
  apply all_margins
  intro B hB
  change B ∈ [outerFirst_0,outerFirst_1,outerFirst_2,outerFirst_3] at hB
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
  obtain ⟨u0,u1,u2,u3⟩ := h
  rcases hB with rfl|rfl|rfl|rfl
  · exact ⟨_,_,OuterMain.caps (by decide +kernel) rfl,u0⟩
  · exact ⟨_,_,OuterMain.caps (by decide +kernel) rfl,u1⟩
  · exact ⟨_,_,OuterPole.caps (by decide +kernel) rfl,u2⟩
  · exact ⟨_,_,OuterPole.caps (by decide +kernel) rfl,u3⟩

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
