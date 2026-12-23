import N18.Radial.ChartDirection

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


theorem c_ok : D.c.Smooth := Jet.affine_ok _ _ _
theorem θ_ok : D.θ.Smooth := Jet.affine_ok _ _ _
theorem α_ok : D.α.Smooth := Jet.affine_ok _ _ _
theorem φ_ok : D.φ.Smooth := Jet.affine_ok _ _ _
theorem t_ok : D.t.Smooth := D.θ_ok.sin
theorem R_ok : D.R.Smooth := D.θ_ok.cos

theorem root_ok (h : D.Good) : D.root.Smooth := by
  apply ((Jet.const_ok _).sub (D.c_ok.mul D.c_ok)).sqrt
  intro z hz
  rw [Jet.sub_val]
  change 0 < 1-D.c.val z*D.c.val z
  obtain ⟨l,r⟩ := abs_lt.mp (h _ hz)
  linarith only [mul_pos (sub_pos.mpr r) (sub_pos.mpr l)]

theorem denom_ok : (D.denom a).Smooth :=
  (Jet.const_ok _).add ((D.c_ok.scale _).mul D.t_ok)

theorem U_ok (h : D.Good) : (D.U a).Smooth :=
  (D.c_ok.add (D.t_ok.scale _)).div (D.denom_ok a)
    (fun _ hz => (D.denom_pos _ h hz).ne')

theorem H_ok (h : D.Good) : (D.H a).Smooth :=
  (((D.root_ok h).scale _).mul D.R_ok).div (D.denom_ok a)
    (fun _ hz => (D.denom_pos _ h hz).ne')

theorem X_ok (h : D.Good) : (D.X a).Smooth :=
  ((D.U_ok a h).mul D.α_ok.sin).add (((D.H_ok a h).mul D.α_ok.cos).mul D.φ_ok.cos)

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
