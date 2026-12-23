import N18.Radial.ChartNorthPick

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Real Mesh Finset Bank Pay Fast.Refine First


variable {d : Fast.Refine.Floor} {D : First.Corners}
    {Q : Quad} {P : Plane} {W : Spacing} {T : Mesh.Tile} {n : ℕ}

theorem pick_ok (h : Aligned Q P) (hw : Fits W T) (hd : Below d D)
    (g : Box.Pair) (V : Fast.Sheet (n+1)) (B : Book (n+1)) :
    Paid T g P D B (Q.pick V W d B) := by
  rw [Quad.pick]
  split
  · exact use_floor h hw hd g V B
  exact paid_of_settles _ _ _ _ (h.settle hw g Q.keep V B)

theorem cover_ok (h : Aligned Q P) (hw : Fits W T) (hd : Below d D)
    (g : Box.Pair) (V : Fast.Sheet (n+1)) (depth : ℕ) (B : Book (n+1)) :
    Paid T g P D B (Quad.cover V depth W d Q B) := by
  induction depth generalizing B T P W Q d D with
  | zero => exact pick_ok h hw hd _ _ _
  | succ depth ih =>
    rw [Quad.cover]
    split
    · exact pick_ok h hw hd _ _ _
    · next a e =>
      exact Paid.join T g P D a
        (ih (h.branch a false) (hw.branch a false) (hd.branch a false) _)
        (ih (h.branch a true) (hw.branch a true) (hd.branch a true) _)

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
