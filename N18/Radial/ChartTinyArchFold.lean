import N18.Radial.ChartTinyArchGuard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

theorem max_extend (l h v a : ℤ) (cs : List Control) (r : ℤ) (hr : 0 ≤ r) :
    Rank.maximum l h v cs (max a r) =
      if 0 ≤ Rank.maximum l h v cs r then max a (Rank.maximum l h v cs r) else -1 := by
  induction cs generalizing r with
  | nil => simp [Rank.maximum,hr]
  | cons c cs ih =>
    rw [Rank.maximum,Rank.maximum]
    split
    · next h =>
      rw [max_left_comm,ih _ (hr.trans (le_max_right ..))]
    simp

theorem max_least (l h v : ℤ) (cs : List Control) (r : ℤ)
    (ok : ∀ c ∈ cs, 0 ≤ Rank.bound l h c.a (c.b*v) ∧ Rank.bound l h c.a (c.b*v) ≤ r) :
    Rank.maximum l h v cs r = r := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨a,b⟩ := ok c (by simp)
    rw [Rank.maximum,if_pos a,max_eq_right b]
    exact ih (fun g hg => ok g (List.mem_cons_of_mem c hg))

theorem max_cat (l h v : ℤ) (xs ys : List Control) (r : ℤ) (hr : 0 ≤ r) :
    Rank.maximum l h v (xs++ys) r =
      if 0 ≤ Rank.maximum l h v xs r then Rank.maximum l h v ys (Rank.maximum l h v xs r) else -1 := by
  induction xs generalizing r with
  | nil => simp [Rank.maximum,hr]
  | cons c cs ih =>
    simp only [List.cons_append,Rank.maximum]
    split
    · exact ih _ (hr.trans (le_max_right ..))
    simp

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
