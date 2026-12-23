import N18.Radial.ChartTinyArchOrbitTensor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Orbit
open Pole Finset 


def averaged (K : Bank.Rates) (i j : Axis) :=
  adjust (K (i.1,true,i.2.2) (j.1,true,j.2.2))
    (K (i.1,true,i.2.2) (j.1,false,j.2.2)) i.2.2 j.2.2

theorem decomposed (r : ℝ) (ps : List Patch) (k l : Fin 22) :
    ∃ (a b : ℝ) (u : Fin 3 → Fin 3 → ℝ), ∀ i j : Phase.Slot,
      Bank.both r ps (k,i) (l,j) = (if i.1 = j.1 then a else b) + u i.2 j.2 := by
  let K := Bank.both r ps
  refine ⟨0,K (k,true,0) (l,false,0) - K (k,true,0) (l,true,0),
    fun i j => K (k,true,i) (l,true,j),?_⟩
  intro i j
  simp only [K,Bank.both,Bank.rule,← Bank.lookup_eq,Bank.Coeff.eval,
    show (j.1 = i.1) = (i.1 = j.1) from propext eq_comm]
  simp only [Bool.true_eq_false,if_false,if_true,Bool.false_eq_true]
  split <;> unfold blend <;> ring

theorem angular (r : ℝ) (ps : List Patch) (k l : Fin 22) (R S : Frame) :
    Phase.tensor R S (fun i j => Bank.both r ps (k,i) (l,j)) ≤
      Phase.tensor R S (fun i j => averaged (Bank.both r ps) (k,i) (l,j)) := by
  obtain ⟨a,b,u,h⟩ := decomposed r ps k l
  simp only [averaged,h,Bool.true_eq_false,if_true,if_false]
  exact tensor_le R S a b u

end Arch.Orbit


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
