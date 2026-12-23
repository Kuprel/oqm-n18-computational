import N18.Radial.ChartInnerBends
import N18.Radial.ChartCurvatureInnerMain
import N18.Radial.ChartCurvatureInnerTip

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Real Chord Mesh N18.Interpolation.LabelLaw.Ball.Offers


namespace InnerMain

variable {E : Set Table} (hE : MeasurableSet E)
include hE

set_option maxHeartbeats 3500000

theorem bends : Bends (Middle.row high (3/50) highPairs E Middle.regular) 0 990000 := by
  constructor
  · have v := along_sweep (a:=0) (b:=990000) (i:=0) (L:=28/5)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[9]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 0 = 0 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := along_sweep (a:=0) (b:=990000) (i:=15000) (L:=9/2)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[10]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 15000 = 3/200 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := along_sweep (a:=0) (b:=990000) (i:=30000) (L:=18/5)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[11]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 30000 = 3/100 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := along_sweep (a:=0) (b:=990000) (i:=45000) (L:=29/10)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[12]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 45000 = 9/200 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := along_sweep (a:=0) (b:=990000) (i:=60000) (L:=271/100)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[13]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 60000 = 3/50 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := across_sweep (a:=0) (b:=990000) (i:=0) (j:=15000) (L:=8)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[0]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 0 = 0 by norm_num [rad], show rad 15000 = 3/200 by norm_num [rad]] at v
    simpa only [Rat.cast_ofNat] using v
  · have v := across_sweep (a:=0) (b:=990000) (i:=15000) (j:=30000) (L:=7)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[1]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 15000 = 3/200 by norm_num [rad], show rad 30000 = 3/100 by norm_num [rad]] at v
    simpa only [Rat.cast_ofNat] using v
  · have v := across_sweep (a:=0) (b:=990000) (i:=30000) (j:=45000) (L:=32/5)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[2]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 30000 = 3/100 by norm_num [rad], show rad 45000 = 9/200 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := across_sweep (a:=0) (b:=990000) (i:=45000) (j:=60000) (L:=61/10)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[3]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 45000 = 9/200 by norm_num [rad], show rad 60000 = 3/50 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := joint_sweep (a:=0) (b:=990000) (i:=0) (j:=30000) (k:=15000) (L:=8)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[0]) (List.getElem_mem _)) (covers (s:=pieces[1]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel) (by unfold Fits; decide +kernel)
    rw [show rad 0 = 0 by norm_num [rad], show rad 30000 = 3/100 by norm_num [rad]] at v
    simpa only [Rat.cast_ofNat] using v
  · have v := joint_sweep (a:=0) (b:=990000) (i:=30000) (j:=60000) (k:=45000) (L:=131/20)
      regular_matches hE (by decide) (by decide) (covers (s:=pieces[2]) (List.getElem_mem _)) (covers (s:=pieces[3]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel) (by unfold Fits; decide +kernel)
    rw [show rad 30000 = 3/100 by norm_num [rad], show rad 60000 = 3/50 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v

theorem tip4 : ∀ y ∈ Icc (angle 977012) (angle 990000),
    Support (fun c => Middle.row high (3/50) highPairs E Middle.regular c y) (23/10) (3/100) (3/50) := by
  have v := across_sweep (a:=977012) (b:=990000) (i:=30000) (j:=60000) (L:=23/10)
    regular_matches hE (by decide) (by decide) tip_covers
    (by decide) (by unfold Fits; decide +kernel)
  rw [show rad 30000 = 3/100 by norm_num [rad], show rad 60000 = 3/50 by norm_num [rad]] at v
  simpa only [Rat.cast_div,Rat.cast_ofNat] using v

theorem tip5 : ∀ y ∈ Icc (angle 977012) (angle 990000),
    Support (fun c => Middle.row high (3/50) highPairs E Middle.regular c y) (23/10) (9/200) (3/50) := by
  have v := across_sweep (a:=977012) (b:=990000) (i:=45000) (j:=60000) (L:=23/10)
    regular_matches hE (by decide) (by decide) tip_covers
    (by decide) (by unfold Fits; decide +kernel)
  rw [show rad 45000 = 9/200 by norm_num [rad], show rad 60000 = 3/50 by norm_num [rad]] at v
  simpa only [Rat.cast_div,Rat.cast_ofNat] using v

end InnerMain

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
