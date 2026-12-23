import N18.Radial.ChartMidCellGram
import N18.Radial.ChartMidFlip

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Mesh Real

theorem expand8 (f : Fin 8 → ℝ) :
    (∑ i, f i) = ∑ j : Fin 2, ∑ k : Fin 4, f (index8 (j,k)) :=
  (Equiv.sum_comp index8 f).symm.trans (Fintype.sum_prod_type _)

namespace Strip
variable (L : Strip)

def knot (i : Fin 2) := if i = 0 then L.left else L.right
def slot (j : Fin 8) := index88 (L.knot (index8.symm j).1,(index8.symm j).2)
def embed : Fin 9 → Fin 89 := Fin.cons 0 (fun j => (L.slot j).succ)
def restrictVec (p : V 89) : V 9 := fun i => p (L.embed i)
def select : Rect 9 89 := fun i j => if L.embed i = j then 1 else 0

theorem select_act (p : V 89) : act L.select p = L.restrictVec p := by
  funext i
  simp [act,Shells.inner,select,restrictVec]

def supports (R : Frame) :=
  Hats.height R ∈ Icc (Lattice.z L.band.val:ℝ) (Lattice.z (L.band.val+1):ℝ)

theorem waves_dot (R : Frame) (hr : L.supports R) (p : V 88) :
    Shells.inner (L.waves (latitude R) (longitude R)) (p ∘ L.slot) =
      Shells.inner (vector (tag L.straight L.positive R)) p := by
  rw [Shells.inner,Shells.inner,expand8,expand88,Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e := Lattice.hat_sum L.straight L.positive L.band hr
    (fun i => tone j (longitude R)*p (index88 (i,j)))
  simp only [Fin.sum_univ_two,waves_eq,Function.comp_apply,slot,Equiv.symm_apply_apply,
    knot,shape,latitude_eq,vector_eq,tag,Fin.isValue,one_ne_zero,if_false,if_true]
  convert e.symm using 1
  · simp only [blend,z,left,right]
    ring
  · refine sum_congr rfl fun _ _ => ?_
    ring

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
