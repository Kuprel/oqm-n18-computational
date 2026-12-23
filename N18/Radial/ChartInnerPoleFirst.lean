import N18.Radial.ChartCurvatureRanges
import N18.Radial.ChartCurvatureInnerPole

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Pay Series N18.Interpolation.LabelLaw.Ball.Offers


namespace InnerPole

set_option maxHeartbeats 1500000

theorem caps0 {B : Block} (h : inside B true 990000 1000000 0 6000 = true) :
    Envelope B high (3/50) (107/100) (569/100) := by
  have g : forRegion B true 990000 1000000 0 6000 Records.polar Records.high
      (3/50) (107/100) (569/100) := by
    refine of_band h ?_ ?_
    · have hq := covers (s:=pieces[0]) (List.getElem_mem _)
      have v := bound_of (m:=false) (d:=3/50) (K:=107/100) (i:=0) (j:=6000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
    · have hq := covers (s:=pieces[4]) (List.getElem_mem _)
      have v := bound_of (m:=true) (d:=3/50) (K:=569/100) (i:=0) (j:=6000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  exact g.envelope polar_matches Box.high_match (by norm_num) (by norm_num) (by norm_num)

theorem caps1 {B : Block} (h : inside B true 990000 1000000 6000 15000 = true) :
    Envelope B high (3/50) (107/100) (524/100) := by
  have g : forRegion B true 990000 1000000 6000 15000 Records.polar Records.high
      (3/50) (107/100) (524/100) := by
    refine of_band h ?_ ?_
    · have hq := covers (s:=pieces[0]) (List.getElem_mem _)
      have v := bound_of (m:=false) (d:=3/50) (K:=107/100) (i:=6000) (j:=15000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
    · have hq := covers (s:=pieces[5]) (List.getElem_mem _)
      have v := bound_of (m:=true) (d:=3/50) (K:=524/100) (i:=6000) (j:=15000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  exact g.envelope polar_matches Box.high_match (by norm_num) (by norm_num) (by norm_num)

theorem caps2 {B : Block} (h : inside B true 990000 1000000 15000 30000 = true) :
    Envelope B high (3/50) (107/100) (460/100) := by
  have g : forRegion B true 990000 1000000 15000 30000 Records.polar Records.high
      (3/50) (107/100) (460/100) := by
    refine of_band h ?_ ?_
    · have hq := covers (s:=pieces[1]) (List.getElem_mem _)
      have v := bound_of (m:=false) (d:=3/50) (K:=107/100) (i:=15000) (j:=30000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
    · have hq := covers (s:=pieces[6]) (List.getElem_mem _)
      have v := bound_of (m:=true) (d:=3/50) (K:=460/100) (i:=15000) (j:=30000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  exact g.envelope polar_matches Box.high_match (by norm_num) (by norm_num) (by norm_num)

theorem caps3 {B : Block} (h : inside B true 990000 1000000 30000 45000 = true) :
    Envelope B high (3/50) (107/100) (366/100) := by
  have g : forRegion B true 990000 1000000 30000 45000 Records.polar Records.high
      (3/50) (107/100) (366/100) := by
    refine of_band h ?_ ?_
    · have hq := covers (s:=pieces[2]) (List.getElem_mem _)
      have v := bound_of (m:=false) (d:=3/50) (K:=107/100) (i:=30000) (j:=45000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
    · have hq := covers (s:=pieces[7]) (List.getElem_mem _)
      have v := bound_of (m:=true) (d:=3/50) (K:=366/100) (i:=30000) (j:=45000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  exact g.envelope polar_matches Box.high_match (by norm_num) (by norm_num) (by norm_num)

theorem caps4 {B : Block} (h : inside B true 990000 1000000 45000 60000 = true) :
    Envelope B high (3/50) (107/100) (300/100) := by
  have g : forRegion B true 990000 1000000 45000 60000 Records.polar Records.high
      (3/50) (107/100) (300/100) := by
    refine of_band h ?_ ?_
    · have hq := covers (s:=pieces[3]) (List.getElem_mem _)
      have v := bound_of (m:=false) (d:=3/50) (K:=107/100) (i:=45000) (j:=60000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
    · have hq := covers (s:=pieces[8]) (List.getElem_mem _)
      have v := bound_of (m:=true) (d:=3/50) (K:=300/100) (i:=45000) (j:=60000)
        (a:=990000) (b:=1000000) hq (by unfold Fits; decide +kernel)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  exact g.envelope polar_matches Box.high_match (by norm_num) (by norm_num) (by norm_num)

end InnerPole

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
