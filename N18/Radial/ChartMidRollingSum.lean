import N18.Radial.ChartMidRolling
import N18.Radial.ChartTinyArchAccrue

namespace N18.Radial.TinyNative.Delta.Quick.Rolling

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (accrued tally empty_cell)

theorem budgetAt_eq (x y : ℤ) (B : Slopes.Book) (cs : List (Key × ℤ)) :
    budgetAt x y B cs = budget (cs.map fun k => (k.2, Slopes.priceAt x y (B.get k.1))) := by
  unfold budgetAt
  split
  · simp [budget]
  · rfl

theorem upper_eq (b : Basis) (B : Slopes.Book) : upper b B = Slopes.upper b B := by
  simp only [upper,budgetAt_eq,Slopes.upper]

def grant (i : Axis) (b : Clip) :=
  tally i.1 b.k.caps * (b.k.mass.get i.2.2 * b.f)

def grants (i : Axis) (bs : List Clip) := (bs.map (grant i)).sum

theorem accrued_cell (xs : Prices) (b : Clip) (i : Axis) :
    entry (accumulate xs b) i = entry xs i + grant i b := by
  rw [accumulate,accrued]
  simp [grant,Vector.get,Fin.cast]

theorem accrued_list (xs : Prices) (bs : List Clip) (i : Axis) :
    entry (bs.foldl accumulate xs) i = entry xs i + grants i bs := by
  induction bs generalizing xs with
  | nil => simp [grants]
  | cons b bs ih =>
    rw [List.foldl_cons,ih,accrued_cell]
    simp [grants,add_assoc]

theorem sum_eq (bs : List Clip) (i : Axis) : entry (sumMass bs) i = grants i bs := by
  rw [sumMass,accrued_list,empty_cell,zero_add]

theorem update_eq (B : Slopes.Book) (d : Stage) (b : Clip) :
    (update B d b).out = (Slopes.cull b B).toList ++ d.out ∧
    ∀ i, entry (update B d b).total i =
      entry d.total i + grants i (Slopes.cull b B).toList - grant i b := by
  simp only [update,upper_eq,Slopes.cull]
  split
  · split
    · next e =>
      rw [← e]
      simp [grants]
    · constructor
      · rfl
      intro i
      simp [grants,accrued_cell,grant]
      ring
  · constructor
    · rfl
    intro i
    simp [grants,accrued_cell,grant,sub_eq_add_neg]

theorem fold_eq (B : Slopes.Book) (bs : List Clip) (d : Stage) :
    (bs.foldl (update B) d).out = (bs.filterMap fun b => Slopes.cull b B).reverse ++ d.out ∧
    ∀ i, entry (bs.foldl (update B) d).total i =
      entry d.total i + grants i (bs.filterMap fun b => Slopes.cull b B) - grants i bs := by
  induction bs generalizing d with
  | nil => simp [grants]
  | cons b bs ih =>
    obtain ⟨a,h⟩ := ih (update B d b)
    obtain ⟨z,q⟩ := update_eq B d b
    rw [List.foldl_cons,List.filterMap_cons,a,z]
    constructor
    · cases Slopes.cull b B <;> simp
    intro i
    rw [h,q]
    cases Slopes.cull b B <;> simp [grants] <;> omega

end N18.Radial.TinyNative.Delta.Quick.Rolling
