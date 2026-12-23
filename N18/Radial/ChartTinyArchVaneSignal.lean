import N18.Radial.ChartTinyArchVaneAngle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed

def one (K : Bank.Rates) (i : Axis) (j : Fin 3) (X : Table) :=
  ∑ k : KeyId, (K i (k,true,j) * mark (k,true,j) X +
    K i (k,false,j) * mark (k,false,j) X)

theorem expression {R : Frame} (hR : Interior R) (s b : Bool)
    (i : Axis) (j : Fin 3) (K : Bank.Rates) :
    one K i j (tag s b R) =
      (∑ k : KeyId, Bank.hat k s b (Hats.height R) *
          (((1+Phase.x R)*K i (k,true,j)+(1-Phase.x R)*K i (k,false,j))/2)) *
      (2 * Cap.shape j (Phase.x R ^ 2)) := by
  have eq (a : Axis) : mark a (tag s b R) =
      Bank.hat a.1 s b (Hats.height R)*Mesh.factor a.2 (Mesh.longitude R) := by
    rw [← hR.regular]
    simp only [mark,feature,columnValue,tag,Bank.hat,Node.component,Node.weight,
      Key.node,Hats.height,ite_mul,zero_mul]
  rw [one,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eq,Mesh.factor,longitude_eq]
  fin_cases j <;> norm_num [Cap.shape] <;> ring

theorem shape_nn (R : Frame) (j : Fin 3) : 0 ≤ Cap.shape j (Phase.x R^2) := by
  let i : Axis := (0,true,j)
  rw [← longitude_eq,← show Real.pi*(Mesh.longitude R/Real.pi)=Mesh.longitude R from
    mul_div_cancel₀ _ Real.pi_pos.ne']
  exact (Cap.wave_eq i _).symm ▸ Cap.wave_nn i _
end Directed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
