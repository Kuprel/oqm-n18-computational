import N18.Radial.ChartCurvatureUnit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Chord Real N18.Interpolation.LabelLaw.Ball.Offers Mesh


open Series (Cell Block Range)

def expense (B : Block) (K L : ℝ) := (K*(rad B.dc)^2 + L*(rad B.dt)^2)/8

variable {u : Cell} {B : Block} {T : Profile} {d K L : ℝ} {ps : List Patch}
  {E : Set Table}

theorem cell_test (u : Cell) (T : Profile) (d : ℝ) (ps : List Patch) (E : Set Table)
    (x y : ℝ) :
    (u.panel T d).test ps E x y = Middle.row T d ps E u.starting (u.C x) (u.θ y) := by
  rw [Panel.test,Series.Cell.ratio]
  rfl

theorem panel_support (hu : Range u B)
    (bias : ∀ y ∈ Icc (angle u.tilt.1) (angle u.tilt.2),
      Support (fun c => Middle.row T d ps E u.starting c y) K (rad u.bias.1) (rad u.bias.2))
    (tilt : ∀ i, Support (Middle.row T d ps E u.starting (u.C (Box.bit i))) L
      (angle u.tilt.1) (angle u.tilt.2)) :
    Box.Square ((u.panel T d).test ps E)
      (K*(rad u.bias.2-rad u.bias.1)^2) (L*(angle u.tilt.2-angle u.tilt.1)^2) := by
  have h₁ := sub_nonneg.mp hu.2.2.2.1.1
  have h₂ := sub_nonneg.mp hu.2.2.2.2.1
  have e : (u.panel T d).test ps E =
      fun x y => Middle.row T d ps E u.starting (u.C x) (u.θ y) := by
    funext x y
    exact cell_test _ _ _ _ _ x y
  rw [e]
  exact ⟨fun y hy => support_unit (bias _ (coordinate_mem h₂ hy)) h₁,
         fun j => support_unit (tilt j) h₂⟩

theorem panel_cost (hu : Range u B) (hk : 0 ≤ K) (hl : 0 ≤ L) :
    (K*(rad u.bias.2-rad u.bias.1)^2 + L*(angle u.tilt.2-angle u.tilt.1)^2)/8 ≤
      expense B K L := by
  obtain ⟨_,_,_,hc,ht⟩ := hu
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.1 hc.2 2) hk)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hl)) (by norm_num)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
