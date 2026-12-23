import N18.Radial.ChartTinyArchShoreTensor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace ShoreBound

def mild (v : ℚ) (K : Bank.Rates) (i j : Axis) :=
  Skewed.roof (w (Skewed.radius v i.1) i.2.2 * w (Skewed.radius v j.1) j.2.2)
    (K (i.1,true,i.2.2) (j.1,true,j.2.2)) (K (i.1,true,i.2.2) (j.1,false,j.2.2))

theorem angled (v : ℚ) (r : ℝ) (ps : List Patch) (k l : Fin 22) {R S : Frame}
    (hR : Interior R) (hS : Interior S)
    (hr : (Skewed.radius v k:ℝ) ≤ - Phase.x R) (hs : (Skewed.radius v l:ℝ) ≤ - Phase.x S) :
    Phase.tensor R S (fun i j => Bank.both r ps (k,i) (l,j)) ≤
      Phase.tensor R S (fun i j => mild v (Bank.both r ps) (k,i) (l,j)) := by
  obtain ⟨a,b,u,h⟩ := Arch.Orbit.decomposed r ps k l
  have e (p t : ℝ) : Skewed.roof p (a+t) (b+t) = Skewed.roof p a b + t := by
    rw [Skewed.roof,Skewed.roof,← max_add_add_right]
    congr 1
    ring
  simp only [mild,h,Bool.true_eq_false,if_true,if_false,e]
  rw [Phase.tensor_add,Phase.tensor_add]
  refine add_le_add ?_ le_rfl
  have q := shade_le hR (Skewed.amount_nn ..) hr
  have f := mul_le_mul q (shade_le hS (Skewed.amount_nn ..) hs)
    (shade_nn (Skewed.amount_nn ..) S) ((shade_nn (Skewed.amount_nn ..) R).trans q)
  rw [neg_mul_neg] at f
  refine (Skewed.side f a b).trans ?_
  rw [Phase.tensor_right R S (fun _ _ => Skewed.roof (shade (Foam.amount v (Native.table k).l) R * shade (Foam.amount v (Native.table l).l) S) a b),
    Phase.tensor_right R S (fun i j => Skewed.roof (w (Skewed.radius v k) i * w (Skewed.radius v l) j) a b),Skewed.average_const]
  exact average_lower R S (Skewed.radius v k) (Skewed.radius v l) a b

end ShoreBound

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
