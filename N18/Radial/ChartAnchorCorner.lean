import N18.Radial.ChartIncBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


open Chart.Lattice
open Mesh (rad)


def endpoint (p : ℕ × ℕ) (b : Bool) := if b then p.2 else p.1

theorem edge_value (p : ℕ × ℕ) (b : Bool) (f : ℕ → ℝ) :
    blend (Box.bit b) (f p.1) (f p.2) = f (endpoint p b) := by
  cases b <;> simp [blend,Box.bit,endpoint]

theorem row_value (L : Layout) (k : Fin 13) (j : Fin (L.rows k)) (b : Bool) :
    blend (Box.bit b) (L.row k j.val) (L.row k (j.val+1)) = L.row k (Layout.place j b).val := by
  cases b <;> simp [blend,Box.bit,Layout.place]

theorem col_value (L : Layout) (j : Fin L.cols) (b : Bool) :
    blend (Box.bit b) (L.col j.val) (L.col (j.val+1)) = L.col (Layout.place j b).val := by
  cases b <;> simp [blend,Box.bit,Layout.place]

variable (L : Layout) (u : Chart.Series.Cell) (v : L.Cells) (k : Four)

theorem bias_corner : (zone L.grid u v).c.val (Box.vertex k) = rad (endpoint u.bias k.1.1) := by
  rw [Zone.c,Jet.affine_val]
  exact edge_value _ _ _

theorem tilt_corner (ht : u.tilt.1 ≤ 1000000 ∧ u.tilt.2 ≤ 1000000) :
    (zone L.grid u v).t.val (Box.vertex k) = rad (endpoint u.tilt k.1.2) := by
  have hu : endpoint u.tilt k.1.2 ≤ 1000000 := by
    rw [endpoint]
    split <;> first | exact ht.2 | exact ht.1
  have hr : (endpoint u.tilt k.1.2:ℝ) ≤ 1000000 := by exact_mod_cast hu
  change sin ((zone L.grid u v).θ.val _) = _
  rw [Zone.θ,Jet.affine_val]
  change sin (blend (Box.bit k.1.2) (Chart.Series.angle u.tilt.1) (Chart.Series.angle u.tilt.2)) = _
  rw [edge_value,Chart.Series.angle,Real.sin_arcsin]
  · have : 0 ≤ rad (endpoint u.tilt k.1.2) := by unfold rad; positivity
    linarith only [this]
  · unfold rad
    linarith only [hr]

theorem row_corner : (zone L.grid u v).α.val (Box.vertex k) =
    L.row v.2.1.1 (Layout.place v.2.1.2 k.2.1).val := by
  rw [Zone.α,Jet.affine_val]
  exact row_value _ _ _ _

theorem col_corner : (zone L.grid u v).φ.val (Box.vertex k) =
    L.col (Layout.place v.2.2 k.2.2).val := by
  rw [Zone.φ,Jet.affine_val]
  exact col_value _ _ _

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
