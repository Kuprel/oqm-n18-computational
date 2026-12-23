import N18.Radial.ChartTinyArchVaneMark

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed

abbrev Pair := TinyNative.Delta.Directed.Pair
abbrev prepare := TinyNative.Delta.Directed.prepare

def person (p : Pair) (i : Axis) :=
  if i.2.1 then vector p.pos i else vector p.neg i

theorem person_eq (U : Cells) (v : Values) (ps : List Vane.Pane) (i : Axis) :
    person (prepare U v ps) i =
      if 1 ≤ i.1.val ∧ i.1.val ≤ 4 then (cost U i ps : ℝ) else vector v i := by
  rcases i with ⟨i,b,j⟩
  cases b <;>
    simp only [person,prepare,TinyNative.Delta.Directed.prepare,
      TinyNative.Delta.Directed.choose,vector,entry_create,face,cost,
      Bool.false_eq_true,if_true,if_false] <;>
    by_cases z : 1 ≤ i.val ∧ i.val ≤ 4 <;> simp only [z,if_false] <;> rfl

theorem billAt_integrable (K : Bank.Rates) (i : Axis) :
    Integrable (billAt K i) tableLaw := by
  have e : billAt K i = (fun X => ∑ j : Axis, K i j * mark j X) := funext (billAt_eq K i)
  rw [e]
  exact integrable_finsetSum _ fun j _ => (mark_int j).const_mul (K i j)

theorem billAt_integral (K : Bank.Rates) (i : Axis) (A : Set Table) :
    (∫ X in A, billAt K i X ∂tableLaw) = Tiny.quote K (masses A) i := by
  simp_rw [billAt_eq]
  rw [integral_finsetSum _ (fun j _ => ((mark_int j).const_mul (K i j)).integrableOn)]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; rfl

theorem paid_on {Q : Scenario} {g : Base} {U M : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup g Q.T) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hm : Cap.symm L) (hs : ∀ i j, L i j = L j i) (hn : ∀ i j, 0 ≤ L i j)
    (hf : Fits M L) (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ regular (omitted Q.T g P))
    (i : Axis) :
    Tiny.quote K (masses A) i ≤ person (prepare U (paidOut M g P) (discarded g P)) i := by
  rw [person_eq]
  split
  · rw [← billAt_integral]
    exact (discarded_bound h hu ok i).integral (billAt_integrable K i).integrableOn sub
  have cov : Covered (fun _ => 0) A (losses Native.table g (corridors P)) :=
    ⟨_,omitted_cover h ok,sub⟩
  have larger : Tiny.quote K (masses A) i ≤ Tiny.quote L (masses A) i :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk i j) (masses_nn A j)
  refine larger.trans ?_
  rw [paidOut,quote_eq hm hs hf,← Cap.twin_quote hm]
  exact quote_mono hn cov.totals i

end Directed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
