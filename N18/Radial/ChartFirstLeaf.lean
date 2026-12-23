import N18.Radial.ChartFirstPlane
import N18.Radial.ChartFirstIssue

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Real Mesh Finset Bank Pay Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


variable {n : ℕ}

theorem issue_ok (P : Fast.Sheet (n+1)) (w : Bool → Bool → Fast.Weights)
    (m : Bool → Bool → ℤ) (B : Book (n+1)) (T : Tile) (g : Box.Pair) (F : Plane)
    (s : Bool → Bool)
    (h : ∀ u v, Encloses (w u v) (fun i => F.h i u v))
    (hw : ∀ u v, (T.node u v).limit ≤ mass (w u v).weight)
    (hm : ∀ u v, Fixed.real (m u v) ≤ F.minorant s u v) :
    Settles T g F B (issue P w m B) := by
  intro E
  have e : F.moments T g E = fun i => ∑ u, ∑ v, volume T g E u v * F.h i u v := by
    funext i
    exact volume_eq _ _ _ _
  rw [e]
  have a (C : Book (n+1)) (u v : Bool) :=
    Step.corner C P (m u v) (h u v) (y:=volume T g E u v)
      ⟨(volume_range T g E u v).1,(volume_range T g E u v).2.trans (hw u v)⟩
  let row (D : Book (n+1)) (u : Bool) :=
    (D.add P (w u false) (m u false)).add P (w u true) (m u true)
  have b (C : Book (n+1)) (u : Bool) :
      Step C (row C u) (fun i => ∑ v, volume T g E u v * F.h i u v)
        (∑ v, volume T g E u v * Fixed.real (m u v)) :=
    Step.two (f:=fun v i => volume T g E u v * F.h i u v)
      (d:=fun v => volume T g E u v * Fixed.real (m u v)) (a C u false) (a _ u true)
  exact (Step.two (f:=fun u i => ∑ v, volume T g E u v * F.h i u v)
    (d:=fun u => ∑ v, volume T g E u v * Fixed.real (m u v))
    (b B false) (b _ true)).mono (F.collect T g E s hm)

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
