import N18.Radial.ChartMidWeightsScale
import N18.Radial.ChartLinks

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Whole

def ratio (w : Site) : ℚ := (w.bias:ℚ)/1000000 /
  (if w.outer then 7/100 else 3/50)

theorem ratio_ok (w : Site) : (ratio w:ℝ) = w.r := by
  simp [ratio,Site.r,Site.c,Mesh.rad,Site.d,Site.endpoint,apply_ite Rat.cast]

def tune (x : ℚ) (l h : List Link) (i j : Fin 88) : ℚ :=
  let a := index88.symm i
  let b := index88.symm j
  if a.2 = b.2 then
    let u := (pick a.1 b.1 l).plus (pick b.1 a.1 l)
    let v := (pick a.1 b.1 h).plus (pick b.1 a.1 h)
    (1-x)*harmonic u a.2 + x*harmonic v a.2
  else 0

def K (w : Site) : Mat 88 88 :=
  let l := lowPairs.map (link true)
  let h := (Site.patches w.outer).map (link false)
  let x := ratio w
  Mat.save fun i j => Fixed.Circle.round (tune x l h i j)

theorem coeff_symm (x y : Coeff) : x.plus y = y.plus x := by
  unfold Coeff.plus
  simp only [add_comm]

theorem tune_symm (x : ℚ) (l h : List Link) (i j : Fin 88) :
    tune x l h i j = tune x l h j i := by
  simp only [tune]
  by_cases e : (index88.symm i).2 = (index88.symm j).2
  · simp only [e,if_true]
    rw [coeff_symm (pick _ _ l),coeff_symm (pick _ _ h)]
  · rw [if_neg e,if_neg (Ne.symm e)]

theorem symm (w : Site) (i j : Fin 88) :
    Mat.read (K w) i j = Mat.read (K w) j i := by
  simp only [K,Mat.read_save]
  rw [tune_symm _ _ _ i j]

theorem near (w : Site) (i j : Fin 88) :
    |kernel w.r (Site.patches w.outer) i j - real (Mat.read (K w) i j)| ≤ tick := by
  rw [abs_sub_comm,K,Mat.read_save]
  have e : (tune (ratio w) (lowPairs.map (link true))
      ((Site.patches w.outer).map (link false)) i j:ℝ) =
      kernel w.r (Site.patches w.outer) i j := by
    simp only [tune,kernel,pick_eq,block,packed,blend]
    split <;> simp [ratio_ok]
  rw [← e]
  simpa only [Near,one_mul] using rounded (tune (ratio w) (lowPairs.map (link true))
    ((Site.patches w.outer).map (link false)) i j)

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
