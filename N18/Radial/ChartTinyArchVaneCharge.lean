import N18.Radial.ChartTinyArchVanePane

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed

def billAt (K : Bank.Rates) (i : Axis) (X : Table) :=
  ∑ j : Fin 3, one K i j X

theorem billAt_eq (K : Bank.Rates) (i : Axis) (X : Table) :
    billAt K i X = ∑ j : Axis, K i j * mark j X := by
  simp only [billAt,one,Fintype.sum_prod_type,Fintype.sum_bool]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]

theorem sum_three (v : Fin 3 → ℚ) :
    ((List.finRange 3).map v).sum = ∑ i, v i := by
  have h (n : ℕ) (g : Fin n → ℚ) : ((List.finRange n).map g).sum = ∑ i, g i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map,
        Fin.sum_univ_succ,ih]
      rfl
  exact h 3 v

theorem part_bound {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) {l u : ℚ} (hl : l < u) (i : Axis) :
    Major ((panel T B l u).cut 1) (billAt K i)
      (TinyNative.Delta.Directed.part U i (pane g B l u) : ℝ) := by
  have hg (j : Fin 3) := one_bound h hu hb hl i j
  unfold Major at hg
  choose G hi hn hm hv using hg
  refine ⟨fun x => ∑ j, G j x, integrable_finsetSum _ (fun j _ => hi j),
    fun x => Finset.sum_nonneg (fun j _ => hn j x),
    fun x hx => Finset.sum_le_sum (fun j _ => hm j x hx),?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j),TinyNative.Delta.Directed.part,
    sum_three,Rat.cast_sum]
  exact Finset.sum_le_sum fun j _ => hv j

end Directed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
