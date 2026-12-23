import N18.Radial.ChartMidQuad

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


namespace Quad
variable {n m k : ℕ}

def packed (P : Quad (n+1)) : Rect (n+1) (n+1) :=
  fun i j => P.K i j + if i = 0 then P.b j + (if j = 0 then P.c else 0) else 0

theorem packed_value (P : Quad (n+1)) (x : V n) :
    cross P.packed (head 1 x) (head 1 x) = P.value (head 1 x) := by
  let u : V (n+1) := head 1 x
  have h : u 0 = 1 := rfl
  have q : cross (fun i j : Fin (n+1) =>
      if i = 0 then P.b j + (if j = 0 then P.c else 0) else 0) u u =
      inner u P.b + P.c := by
    rw [cross,inner,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (by
      intro i _ hi
      simp [act,inner,hi])]
    rw [inner_comm u P.b]
    simp [act,inner,h,add_mul,Finset.sum_add_distrib,ite_mul]
  unfold packed
  rw [cross,cross_sum,value]
  exact (congrArg (cross P.K u u + ·) q).trans (add_assoc _ _ _).symm

def fee (D : Rect m k) (X : Rect n k) (b : V n) : Quad k :=
  ⟨fun i j => (∑ a, D a i * D a j) / 2,fun i => -pull X b i,0⟩

theorem fee_value (D : Rect m k) (X : Rect n k) (b : V n) (x : V k) :
    (fee D X b).value x = normSq (act D x)/2 - inner b (act X x) := by
  have h : cross (fun i j => (∑ a, D a i * D a j)/2) x x = normSq (act D x)/2 := by
    let T : Rect k m := fun i j => D j i
    have he : pull T x = act D x := rfl
    rw [← he,← gram_eval,cross,cross,inner,inner,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_assoc]
    congr 1
    rw [act,act,inner,inner,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
  rw [commute,value,fee]
  simp only [h,add_zero,sub_eq_add_neg]
  congr 1
  simp [inner]

end Quad

end Moment
end
end N18.Interpolation.Shells
