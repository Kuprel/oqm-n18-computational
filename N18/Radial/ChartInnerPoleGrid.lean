import N18.Radial.ChartInnerBends
import N18.Radial.ChartCurvatureInnerPole

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Real Chord Mesh N18.Interpolation.LabelLaw.Ball.Offers


namespace InnerPole

variable {E : Set Table} (hE : MeasurableSet E)
include hE

set_option maxHeartbeats 3500000

theorem bends : Bends (Middle.row high (3/50) highPairs E Middle.polar) 990000 1000000 := by
  constructor
  · have v := along_sweep (a:=990000) (b:=1000000) (i:=0) (L:=28/5)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[9]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 0 = 0 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := along_sweep (a:=990000) (b:=1000000) (i:=15000) (L:=9/2)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[10]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 15000 = 3/200 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := along_sweep (a:=990000) (b:=1000000) (i:=30000) (L:=18/5)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[11]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 30000 = 3/100 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := along_sweep (a:=990000) (b:=1000000) (i:=45000) (L:=29/10)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[12]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 45000 = 9/200 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := along_sweep (a:=990000) (b:=1000000) (i:=60000) (L:=271/100)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[13]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 60000 = 3/50 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := across_sweep (a:=990000) (b:=1000000) (i:=0) (j:=15000) (L:=8)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[0]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 0 = 0 by norm_num [rad], show rad 15000 = 3/200 by norm_num [rad]] at v
    simpa only [Rat.cast_ofNat] using v
  · have v := across_sweep (a:=990000) (b:=1000000) (i:=15000) (j:=30000) (L:=7)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[1]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 15000 = 3/200 by norm_num [rad], show rad 30000 = 3/100 by norm_num [rad]] at v
    simpa only [Rat.cast_ofNat] using v
  · have v := across_sweep (a:=990000) (b:=1000000) (i:=30000) (j:=45000) (L:=32/5)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[2]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 30000 = 3/100 by norm_num [rad], show rad 45000 = 9/200 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := across_sweep (a:=990000) (b:=1000000) (i:=45000) (j:=60000) (L:=61/10)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[3]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel)
    rw [show rad 45000 = 9/200 by norm_num [rad], show rad 60000 = 3/50 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v
  · have v := joint_sweep (a:=990000) (b:=1000000) (i:=0) (j:=30000) (k:=15000) (L:=8)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[0]) (List.getElem_mem _)) (covers (s:=pieces[1]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel) (by unfold Fits; decide +kernel)
    rw [show rad 0 = 0 by norm_num [rad], show rad 30000 = 3/100 by norm_num [rad]] at v
    simpa only [Rat.cast_ofNat] using v
  · have v := joint_sweep (a:=990000) (b:=1000000) (i:=30000) (j:=60000) (k:=45000) (L:=131/20)
      polar_matches hE (by decide) (by decide) (covers (s:=pieces[2]) (List.getElem_mem _)) (covers (s:=pieces[3]) (List.getElem_mem _))
      (by decide) (by unfold Fits; decide +kernel) (by unfold Fits; decide +kernel)
    rw [show rad 30000 = 3/100 by norm_num [rad], show rad 60000 = 3/50 by norm_num [rad]] at v
    simpa only [Rat.cast_div,Rat.cast_ofNat] using v

theorem tip0 : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => Middle.row high (3/50) highPairs E Middle.polar c y) (107/100) 0 (3/200) := by
  have v := across_sweep (a:=990000) (b:=1000000) (i:=0) (j:=15000) (L:=107/100)
    polar_matches hE (by decide) (by decide) (covers (s:=pieces[0]) (List.getElem_mem _))
    (by decide) (by unfold Fits; decide +kernel)
  rw [show rad 0 = 0 by norm_num [rad], show rad 15000 = 3/200 by norm_num [rad]] at v
  simpa only [Rat.cast_div,Rat.cast_ofNat] using v

theorem tip1 : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => Middle.row high (3/50) highPairs E Middle.polar c y) (107/100) (3/200) (3/100) := by
  have v := across_sweep (a:=990000) (b:=1000000) (i:=15000) (j:=30000) (L:=107/100)
    polar_matches hE (by decide) (by decide) (covers (s:=pieces[1]) (List.getElem_mem _))
    (by decide) (by unfold Fits; decide +kernel)
  rw [show rad 15000 = 3/200 by norm_num [rad], show rad 30000 = 3/100 by norm_num [rad]] at v
  simpa only [Rat.cast_div,Rat.cast_ofNat] using v

theorem tip2 : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => Middle.row high (3/50) highPairs E Middle.polar c y) (107/100) (3/100) (9/200) := by
  have v := across_sweep (a:=990000) (b:=1000000) (i:=30000) (j:=45000) (L:=107/100)
    polar_matches hE (by decide) (by decide) (covers (s:=pieces[2]) (List.getElem_mem _))
    (by decide) (by unfold Fits; decide +kernel)
  rw [show rad 30000 = 3/100 by norm_num [rad], show rad 45000 = 9/200 by norm_num [rad]] at v
  simpa only [Rat.cast_div,Rat.cast_ofNat] using v

theorem tip3 : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => Middle.row high (3/50) highPairs E Middle.polar c y) (107/100) (9/200) (3/50) := by
  have v := across_sweep (a:=990000) (b:=1000000) (i:=45000) (j:=60000) (L:=107/100)
    polar_matches hE (by decide) (by decide) (covers (s:=pieces[3]) (List.getElem_mem _))
    (by decide) (by unfold Fits; decide +kernel)
  rw [show rad 45000 = 9/200 by norm_num [rad], show rad 60000 = 3/50 by norm_num [rad]] at v
  simpa only [Rat.cast_div,Rat.cast_ofNat] using v

theorem tip4 : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => Middle.row high (3/50) highPairs E Middle.polar c y) (23/10) (3/100) (3/50) := by
  have v := joint_sweep (a:=990000) (b:=1000000) (i:=30000) (j:=60000) (k:=45000) (L:=23/10)
    polar_matches hE (by decide) (by decide) (covers (s:=pieces[2]) (List.getElem_mem _)) (covers (s:=pieces[3]) (List.getElem_mem _))
    (by decide) (by unfold Fits; decide +kernel) (by unfold Fits; decide +kernel)
  rw [show rad 30000 = 3/100 by norm_num [rad], show rad 60000 = 3/50 by norm_num [rad]] at v
  simpa only [Rat.cast_div,Rat.cast_ofNat] using v

theorem special (g : PoleNodes (Middle.row high (3/50) highPairs E Middle.polar)) :
    PoleMargins (Middle.row high (3/50) highPairs E Middle.polar) := by
  have h := bends hE
  obtain ⟨q,r,s,t,w⟩ := g
  refine ⟨q,?_,tip0 hE,r,?_,tip1 hE,s,?_,tip2 hE,t,?_,tip3 hE,w,h.at₄⟩
  · rw [show (560/100:ℝ) = 28/5 by norm_num]; exact h.at₀
  · rw [show (450/100:ℝ) = 9/2 by norm_num]; exact h.at₁
  · rw [show (360/100:ℝ) = 18/5 by norm_num]; exact h.at₂
  · rw [show (290/100:ℝ) = 29/10 by norm_num]; exact h.at₃

end InnerPole

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
