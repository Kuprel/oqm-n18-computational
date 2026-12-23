import N18.Radial.ChartTables

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open N18.Interpolation.LabelLaw.Ball.Offers Finset

def hat (i : Fin 22) (s b : Bool) (z : ℝ) :=
  let a := catalogue i
  if (s,b)=(a.straight,a.positive) then Hats.hat a.l a.m a.r z else 0

theorem entry_eq {q : Patch} (h : matchPair q = true) (s b : Bool) (z : ℝ) :
    Chart.entry q s b z = ∑ i, (inc q i:ℝ)*hat i s b z := by
  have spike (j : Fin 22) (x : ℚ) :
      (∑ i, ((if i=j then x else 0 : ℚ):ℝ)*hat i s b z) = (x:ℝ)*hat j s b z := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro i _ e
      simp [e]
  simp only [inc,Rat.cast_add, add_mul, Finset.sum_add_distrib,spike]
  have el : hat (index (left q)) s b z =
      if (s,b)=(true,true) then Hats.hat q.u.l q.u.m q.u.r z else 0 := by
    rw [hat,(indices h).1]
    rfl
  have er : hat (index (right q)) s b z =
      if (s,b)=(q.straight,q.positive) then Hats.hat q.v.l q.v.m q.v.r z else 0 := by
    rw [hat,(indices h).2]
    rfl
  simp only [el,er,Chart.entry,Patch.total,Rat.cast_mul]
  split_ifs <;> ring

theorem tally_eq_index {ps : List Patch} (h : ps.all matchPair = true) (s b : Bool) (z : ℝ) :
    tally ps s b z = ∑ i, (sumInc i ps:ℝ)*hat i s b z := by
  induction ps with
  | nil => simp [tally,sumInc]
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [tally,entry_eq h.1,ih h.2]
    simp only [sumInc,Rat.cast_add,add_mul,sum_add_distrib]

theorem field_eq_index {ps : List Patch} (h : ps.all matchPair = true) (r : ℝ) (s b : Bool) (z : ℝ) :
    incidenceField r ps s b z =
      ∑ i, blend r (sumInc i lowPairs) (sumInc i ps)*hat i s b z := by
  rw [incidenceField,tally_eq_index known_zero,tally_eq_index h]
  simp only [blend,mul_sum,add_mul,mul_assoc,sum_add_distrib]

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
