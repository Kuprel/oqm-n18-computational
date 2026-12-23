import N18.Radial.ChartFirstPortions

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled


theorem signs_same {Q : Quad} {extra : Bool} (h : (Q.cut extra).isSome = false)
    (b : Bool) : (Q.scores b).mixed = false := by
  have g : ((Q.scores false).mixed || (Q.scores true).mixed) = false := by
    cases e : ((Q.scores false).mixed || (Q.scores true).mixed)
    · rfl
    · simp only [Quad.cut,Scores.cutting,e,if_true] at h
      split_ifs at h <;> contradiction
  cases b
  · exact (Bool.or_eq_false_iff.mp g).1
  · exact (Bool.or_eq_false_iff.mp g).2

theorem signs_nonnegative {s : Scores} (h : s.mixed = false) (x : ℤ)
    (g : x = s.a ∨ x = s.b ∨ x = s.c ∨ x = s.d) :
    (if s.rising then x else 0) = max 0 x := by
  have k : 0 ≤ s.minimum ∨ s.maximum ≤ 0 := by
    by_cases e : s.minimum < 0
    · right
      simpa [Scores.mixed,e] using h
    · exact Or.inl (le_of_not_gt e)
  simp only [Scores.minimum,Scores.maximum,le_min_iff,max_le_iff] at k
  simp only [Scores.rising,decide_eq_true_eq]
  split_ifs <;> omega

theorem chosen_charge {Q : Quad} {extra : Bool} (h : (Q.cut extra).isSome = false)
    (u v : Bool) : (Q.corner u v).charge Q.signs = best (Q.corner u v) := by
  have g (b : Bool) :
      (if (Q.scores b).rising then (Q.corner u v).signed.get b else 0) =
        max 0 ((Q.corner u v).signed.get b) := by
    apply signs_nonnegative (signs_same h b)
    cases u <;> cases v <;> simp [Quad.scores]
  exact congrArg (· - (Q.corner u v).fee) (congrArg₂ (· + ·) (g false) (g true))

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem divided_ok (Z : Test r c) (x : Cell r c) :
    divided (Pooled.pattern Z) x = ((Z.quad x).cut Z.extra).isSome := by
  simp only [divided,Pooled.pattern,Fast.keep_ok,Fast.cache_ok,Fast.save4_ok]

theorem part_ok (Z : Test r c) (x : Cell r c) (u : Bool) :
    part (Pooled.pattern Z) x u =
      if divided (Pooled.pattern Z) x then 0 else (Z.spacing x).weight u := by
  rw [part]
  split
  · rfl
  · simp only [Pooled.pattern,Fast.keep_ok,Fast.cache_ok,Fast.save2_ok]
    rfl

variable (L : Layout)

theorem corner_eq (Z : Test L.rows L.cols) (x : L.Cells) (u v : Bool) :
    (Z.quad x).corner u v = spot Z (L.location x u v) := by
  simp only [Quad.corner,Test.quad,Fast.save4_ok]
  rfl

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
