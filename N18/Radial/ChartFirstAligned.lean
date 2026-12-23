import N18.Radial.ChartFirstAverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset Pay Fixed Fast.Refine


variable {Q : Quad} {P : Plane} {W : Spacing} {T : Mesh.Tile} {n : ℕ}

theorem Aligned.branch (h : Aligned Q P) (along s : Bool) :
    Aligned (Q.branch (Q.midline along) along s) (P.restrict along s) := by
  obtain ⟨i,j,e,h⟩ := h
  refine ⟨i,j,e,?_⟩
  unfold Marks at *
  intro a b
  cases along
  · simp only [Quad.corner,Quad.branch,Quad.midline,Fast.save4_ok,Fast.save2_ok,
      Plane.restrict,halfSample,midpointSample,Bool.false_eq_true,if_false]
    by_cases u : b = s
    · subst b
      cases s <;> exact h _ _
    · simp only [u,if_false]
      exact (h a false).midpoint (h a true)
  · simp only [Quad.corner,Quad.branch,Quad.midline,Fast.save4_ok,Fast.save2_ok,
      Plane.restrict,halfSample,midpointSample,if_true]
    by_cases u : a = s
    · subst a
      cases s <;> exact h _ _
    · simp only [u,if_false]
      exact (h false b).midpoint (h true b)

theorem Aligned.settle (h : Aligned Q P) (hw : Fits W T) (g : Box.Pair)
    (signs : Bool → Bool) (V : Fast.Sheet (n+1)) (B : Book (n+1)) :
    Settles T g P B (Q.settle W signs V B) := by
  obtain ⟨i,j,e,h⟩ := h
  unfold Marks at h
  simp only [Quad.settle,Fast.save2_ok]
  apply issue_ok _ _ _ _ _ _ _ signs
  · exact fun u v => (h u v).encloses e W u
  · exact fun u v => hw.weight u v
  · exact fun u v => (h u v).lower signs

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
