import N18.Majority.Pool

/-! # Splitting each transfer by the shared outcome -/
noncomputable section
namespace N18.Majority
open Harmonic (quoteAt sg)

def capAt (x y : Source) (j : Bool) := min (x.side j) (y.side j)/2

def assign (x y : Source) (a : ℝ) (j : Bool) :=
  if j then min a (capAt x y true) else a - min a (capAt x y true)

theorem assigned (x y : Source) (a : ℝ) :
    assign x y a true + assign x y a false = a := by simp [assign]

theorem cap_pos (x y : Source) (j : Bool) : 0 ≤ capAt x y j :=
  div_nonneg (le_min (side_nn ..) (side_nn ..)) (by norm_num)

theorem assigned_bound {x y : Source} {a : ℝ} (ha : 0 ≤ a) (h : a ≤ capacity x y) (j : Bool) :
    0 ≤ assign x y a j ∧ 2*assign x y a j ≤ x.side j ∧ 2*assign x y a j ≤ y.side j := by
  have k : a ≤ capAt x y true + capAt x y false := by
    simpa only [capacity,add_div,capAt] using h
  have e : 0 ≤ assign x y a j ∧ assign x y a j ≤ capAt x y j := by
    cases j
    · simp only [assign,Bool.false_eq_true,↓reduceIte]
      exact ⟨sub_nonneg.mpr (min_le_left ..),sub_le_iff_le_add'.mpr
        (by rw [← min_add_add_right]; exact le_min (le_add_of_nonneg_right (cap_pos ..)) k)⟩
    · exact ⟨le_min ha (cap_pos ..),min_le_right ..⟩
  have l := (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp e.2
  exact ⟨e.1,l.trans (min_le_left ..),l.trans (min_le_right ..)⟩

theorem source_quote {x : Source} (h : 0 ≤ x.bias) :
    x.total = quoteAt true x.bias x.proj := by
  simp only [Source.total,Source.side,branch,oriented,quoteAt,sg,↓reduceIte,
    Bool.false_eq_true,abs_eq_max_neg]
  rcases le_total x.proj 0 with k|k
  · rw [max_eq_right (by linarith : x.proj ≤ -x.proj),
      max_eq_right (by linarith : x.proj-x.bias ≤ 0),zero_add]
    rcases le_total x.bias (-x.proj) with e|e
    · rw [max_eq_right e,max_eq_left (sub_nonneg.mpr e)];ring
    · rw [max_eq_left e,max_eq_right (sub_nonpos.mpr e)];ring
  · rw [max_eq_left (by linarith : -x.proj ≤ x.proj),
      max_eq_right (by linarith : -x.proj-x.bias ≤ 0),add_zero]
    rcases le_total x.bias x.proj with e|e
    · rw [max_eq_right e,max_eq_left (sub_nonneg.mpr e)];ring
    · rw [max_eq_left e,max_eq_right (sub_nonpos.mpr e)];ring

def fromOutcomes (x y z : Source) (i j k : ℝ) (α : Bool) :=
  move (x.side α) (y.side α) (z.side α) (assign y z i α) (assign z x j α) (assign x y k α)

structure Feasible (x y z : Source) (i j k : ℝ) : Prop where
  first : 0 ≤ i ∧ i ≤ capacity y z
  second : 0 ≤ j ∧ j ≤ capacity z x
  third : 0 ≤ k ∧ k ≤ capacity x y

theorem Feasible.nonneg {x y z : Source} {i j k : ℝ} (h : Feasible x y z i j k) (α : Bool) :
    (fromOutcomes x y z i j k α).Nonneg := by
  have a := assigned_bound h.first.1 h.first.2 α
  have b := assigned_bound h.second.1 h.second.2 α
  have c := assigned_bound h.third.1 h.third.2 α
  exact move_nonneg a.1 b.1 c.1 (by linarith only [b.2.2,c.2.1])
    (by linarith only [c.2.2,a.2.1]) (by linarith only [a.2.2,b.2.1])

theorem both_outcomes (x y z : Source) (i j k : ℝ) (f : Weights) :
    (fromOutcomes x y z i j k true).dot f + (fromOutcomes x y z i j k false).dot f =
      (move x.total y.total z.total i j k).dot f := by
  have E (x y : Source) (a : ℝ) : assign x y a false = a - assign x y a true := rfl
  simp only [fromOutcomes,E,Source.total,Weights.dot,move]
  ring

#print axioms Feasible.nonneg
#print axioms both_outcomes
end N18.Majority
