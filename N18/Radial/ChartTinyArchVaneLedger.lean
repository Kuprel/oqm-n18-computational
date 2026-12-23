import N18.Radial.ChartTinyArchVaneCash

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed

theorem rate_ok {p : Pair} (hp : p.check = true) (y : Fast.Word) :
    Grounded (p.rate y) ∧ Alone (p.rate y) := by
  obtain ⟨h,k⟩ := Bool.and_eq_true _ _ |>.mp hp
  have eq (i : Axis) (hi : i.1.val = 0 ∨ 9 ≤ i.1.val) : TinyNative.Delta.entry (p.rate y) i = 0 := by
    have a : TinyNative.Delta.entry p.pos i = 0 := (of_decide_eq_true (every_ok h i) :
      i.1.val = 0 ∨ 9 ≤ i.1.val → TinyNative.Delta.entry p.pos i = 0) hi
    have b : TinyNative.Delta.entry p.neg i = 0 := (of_decide_eq_true (every_ok k i) :
      i.1.val = 0 ∨ 9 ≤ i.1.val → TinyNative.Delta.entry p.neg i = 0) hi
    simp only [TinyNative.Delta.Directed.Pair.rate,entry_create,entry_face,a,b]
    simp [Vane.roof,Vane.mix]
  constructor
  · intro i hi j
    have e : ∀ i : Fin 9, level i = 0 → i.val = 0 := by decide +kernel
    exact eq _ (Or.inl (e i hi))
  intro i hi
  rw [vector,eq i (Or.inr hi),Rat.cast_zero]

theorem net_lower {y : Fast.Word} {X : Table}
    (hx : Phase.x X.1.1 ∈ Icc (rat y.a:ℝ) (rat y.b:ℝ))
    (Q : Scenario) (p : Pair) : due Q (p.rate y) X ≤ net Q p X := by
  refine sub_le_sub_left ?_ _
  have split (v : Axis → ℝ) :
      bill mark v X =
      ∑ k : KeyId, ∑ j : Fin 3,
        (mark (k,true,j) X * v (k,true,j) + mark (k,false,j) X * v (k,false,j)) := by
    rw [bill,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp
  rw [split,split]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left
    (vane_roof hx (TinyNative.Delta.entry p.pos (k,true,j)) (TinyNative.Delta.entry p.neg (k,false,j)))
    (mul_nonneg (Orbit.weight_nn k X) (Phase.width_nn X.1.1 j))
  simp only [Orbit.mark_eq,Phase.slot,Phase.sideWeight,person,Bool.false_eq_true,
    if_true,if_false,vector,TinyNative.Delta.Directed.Pair.rate,entry_create,
    entry_face]
  simp only [TinyNative.Delta.entry] at h ⊢
  linarith only [h]

end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
