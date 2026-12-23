import N18.Radial.ChartLatitudeRule
import N18.Radial.ChartFirstPays
import N18.Radial.ChartFirstAnisoNorth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine First First.Rules North Fast.Refine.Latitude

variable {n : ℕ} {pay : ByRule.Rule n}

theorem fixedPays (select : Fast.Weights → ℤ → Fin n) : Pays (assign select) := by
  intro B w m H y h hy
  unfold assign
  exact Step.push B m h ⟨h.pos.le,le_rfl⟩ hy

theorem send_ok (hp : Pays pay) (w : Bool → Bool → Fast.Weights)
    (m : Bool → Bool → ℤ) (B : Book n) (T : Tile) (g : Box.Pair) (F : Plane)
    (s : Bool → Bool)
    (h : ∀ u v, Encloses (w u v) (fun i => F.h i u v))
    (hw : ∀ u v, (T.node u v).limit ≤ mass (w u v).weight)
    (hm : ∀ u v, Fixed.real (m u v) ≤ F.minorant s u v) :
    Settles T g F B (send pay w m B) := by
  intro E
  have e : F.moments T g E = fun i => ∑ u, ∑ v, volume T g E u v * F.h i u v := by
    funext i
    exact volume_eq _ _ _ _
  rw [e]
  have a (C : Book n) (u v : Bool) :=
    hp C (w u v) (m u v) _ (volume T g E u v) (h u v)
      ⟨(volume_range T g E u v).1,(volume_range T g E u v).2.trans (hw u v)⟩
  let row (D : Book n) (u : Bool) :=
    pay (pay D (w u false) (m u false)) (w u true) (m u true)
  have b (C : Book n) (u : Bool) :
      Step C (row C u) (fun i => ∑ v, volume T g E u v * F.h i u v)
        (∑ v, volume T g E u v * Fixed.real (m u v)) :=
    Step.two (f:=fun v i => volume T g E u v * F.h i u v)
      (d:=fun v => volume T g E u v * Fixed.real (m u v)) (a C u false) (a _ u true)
  exact (Step.two (f:=fun u i => ∑ v, volume T g E u v * F.h i u v)
    (d:=fun u => ∑ v, volume T g E u v * Fixed.real (m u v))
    (b B false) (b _ true)).mono (F.collect T g E s hm)

end Chart.Latitude
end
end N18.Interpolation.LabelLaw.Ball
