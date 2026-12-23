import N18.Radial.ChartFirstPays

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Rules
open Pool


variable {n : ℕ} {pay : ByRule.Rule n}

theorem settle_ok {Q : Quad} {P : Plane} {W : Spacing} {T : Tile}
    (hp : Pays pay) (h : Aligned Q P) (hw : Fits W T) (g : Box.Pair) (B : Book n) :
    Settles T g P B (ByRule.settle pay W Q B) := by
  intro E
  obtain ⟨i,j,e,h⟩ := h
  unfold Marks at h
  let w (u v : Bool) := (Q.corner u v).weight (W.weight u)
  let m (u v : Bool) := (Q.corner u v).charge Q.signs
  have a (C : Book n) (u v : Bool) :=
    hp C (w u v) (m u v) (fun k => P.h k u v) (volume T g E u v)
      ((h u v).encloses e W u)
      ⟨(volume_range T g E u v).1,(volume_range T g E u v).2.trans (hw.weight u v)⟩
  let row (C : Book n) (u : Bool) :=
    pay (pay C (w u false) (m u false)) (w u true) (m u true)
  have b (C : Book n) (u : Bool) :
      Step C (row C u) (fun k => ∑ v, volume T g E u v * P.h k u v)
        (∑ v, volume T g E u v * Fixed.real (m u v)) :=
    Step.two (f:=fun v k => volume T g E u v * P.h k u v)
      (d:=fun v => volume T g E u v * Fixed.real (m u v)) (a C u false) (a _ u true)
  have em : P.moments T g E = fun k => ∑ u, ∑ v, volume T g E u v * P.h k u v := by
    funext k
    exact volume_eq _ _ _ _
  simp only [ByRule.settle,Fast.save2_ok,em]
  exact (Step.two (f:=fun u k => ∑ v, volume T g E u v * P.h k u v)
    (d:=fun u => ∑ v, volume T g E u v * Fixed.real (m u v))
    (b B false) (b _ true)).mono
      (P.collect T g E Q.signs (fun u v => (h u v).lower Q.signs))

theorem process_ok {Q : Quad} {P : Plane} {W : Spacing} {T : Tile}
    (hp : Pays pay) (h : Aligned Q P) (hw : Fits W T) (g : Box.Pair)
    (extra : Bool) (depth : ℕ) (B : Book n) :
    Settles T g P B (ByRule.process extra pay depth W Q B) := by
  induction depth generalizing B T P W Q with
  | zero => exact settle_ok hp h hw g B
  | succ d ih =>
    rw [ByRule.process]
    split
    · exact settle_ok hp h hw g B
    · next along _ =>
      simp only [eager_midline]
      exact Settles.join T along g P
        (ih (h.branch along false) (hw.branch along false) _)
        (ih (h.branch along true) (hw.branch along true) _)

end Rules

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
