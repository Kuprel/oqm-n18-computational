import N18.Radial.ChartMatch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (q : Ball.Data) (d : ℝ) (s b : Bool)

def signed (a : Bool) :=
  (D.combined a d (Three.ofData (source D.u) s) (Three.ofData q s)).scale (sign b)

theorem signed_ok (h : D.Good) (a : Bool) : (D.signed q d s b a).Smooth :=
  (D.combined_ok a d h _ _).scale _

theorem signed_eq {P : Profile} (hq : Matches q P) (hd : d ≠ 0)
    {z : Point} (hz : z ∈ cube Pair) :
    (D.u.panel P d).surface (z (false,false)) (z (false,true)) s b (D.α.val z) (D.φ.val z) =
      Jet.demand (D.signed q d s b) z := by
  obtain ⟨hp,ep⟩ := source_ok D.u
  obtain ⟨hq,eq⟩ := hq
  simp only [Series.Cell.panel,density,ep,eq,← D.c_eq,← D.θ_eq]
  change max 0 (sign b * raw _ _ _ _ _ _ (D.t.val z) _ _ _) +
    max 0 (sign b * raw _ _ _ _ _ _ (D.t.val z) _ _ _) = _
  rw [D.as_raw true d hd _ _ hp hq s hz,D.as_raw false d hd _ _ hp hq s hz]
  rfl

end Zone

variable {I K : Type} (G : Grid I K) (u : Series.Cell) (i : I)
def zone := Zone.mk u (G.tile i)

theorem surface_eq {P : Profile} {d : ℝ} {q : Ball.Data} (hq : Matches q P) (hd : d ≠ 0)
    {z : Point} (hz : z ∈ cube Pair) :
    function G (u.panel P d).surface i z =
      Jet.demand ((zone G u i).signed q d (G.kind i).1 (G.kind i).2) z := by
  rw [← Zone.signed_eq _ _ _ _ _ hq hd hz]
  simp only [zone,Zone.α,Zone.φ,Jet.affine_val,function,atTile]

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
