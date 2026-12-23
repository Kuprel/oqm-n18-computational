import N18.Radial.ChartTinyArchShadeMark

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta




namespace ShadePay


open Arch.Directed


theorem person_eq (U : Cells) (ps : List Vane.Pane) (i : Axis) :
    person (Shade.prepared U ps) i =
      if 1 ≤ i.1.val ∧ i.1.val ≤ 8 then (Arch.Directed.cost U i ps : ℝ) else 0 := by
  rcases i with ⟨i,b,j⟩
  cases b <;>
    simp only [person,Shade.prepared,Shade.slow,vector,entry_create,face,Arch.Directed.cost,
      Bool.false_eq_true,if_true,if_false] <;>
    by_cases z : 1 ≤ i.val ∧ i.val ≤ 8 <;> simp only [z,if_false,Rat.cast_zero] <;> rfl

theorem glowPay {Q : Scenario} {g : Base} {U : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup g Q.T) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hb : Cap.bound L) (ha : MeasurableSet A) (ht : ∀ x ∈ A, x ∈ omitted Q.T g P)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ regular (omitted Q.T g P))
    (i : Axis) :
    Tiny.quote K (masses A) i ≤ person (Shade.prepared U (lossesAll g P)) i := by
  rw [person_eq]
  split
  · rw [← billAt_integral]
    exact (glowLoss h hu ok i).integral (billAt_integrable K i).integrableOn sub
  next hi =>
    have e : Cap.elevation i = 0 := by
      rw [Cap.elevation]
      split
      · have z : i.1 = 0 := Fin.ext (by omega)
        rw [z]
        norm_num [catalogue]
      rfl
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : partner j
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ (masses_nn A j)
      exact ((hk i j).trans (hb i j hj)).trans_eq (by rw [e,mul_zero])
    rw [masses_secondary ha (fun x hx => omitted_partner (ht x hx)) j hj,mul_zero]

end ShadePay

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
