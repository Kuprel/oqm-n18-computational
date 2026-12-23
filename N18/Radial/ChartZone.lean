import N18.Radial.ChartAffine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


structure Zone where
  u : Series.Cell
  tile : Tile

namespace Zone
variable (D : Zone)

def c := Jet.affine (false,false) (rad D.u.bias.1) (rad D.u.bias.2)
def θ := Jet.affine (false,true) (Series.angle D.u.tilt.1) (Series.angle D.u.tilt.2)
def α := Jet.affine (true,false) D.tile.a D.tile.b
def φ := Jet.affine (true,true) D.tile.d D.tile.e

def Good := ∀ z ∈ cube Pair, |D.c.val z| < 1

theorem c_eq (z : Point) : D.c.val z = D.u.C (z (false,false)) :=
  Jet.affine_val _ _ _ _

theorem θ_eq (z : Point) : D.θ.val z = D.u.θ (z (false,true)) :=
  Jet.affine_val _ _ _ _

theorem good (h : D.u.bias.1 ≤ 70000 ∧ D.u.bias.2 ≤ 70000) : D.Good := by
  intro z hz
  have h0 : 0 ≤ rad D.u.bias.1 := by unfold rad; positivity
  have h1 : 0 ≤ rad D.u.bias.2 := by unfold rad; positivity
  have hx : z (false,false) ∈ Icc (0:ℝ) 1 := ⟨hz.1 _,hz.2 _⟩
  have b := blend_mono hx (Series.Block.rad_mono (show D.u.bias.1 < 70001 by omega)).le
    (Series.Block.rad_mono (show D.u.bias.2 < 70001 by omega)).le
  rw [blend_repeat] at b
  rw [c_eq,Series.Cell.C,abs_of_nonneg (blend_nonneg hx.1 hx.2 h0 h1)]
  exact b.trans_lt (by norm_num [rad])

theorem cos_nn {z : Point} (hz : z ∈ cube Pair) : 0 ≤ cos (D.θ.val z) := by
  apply Real.cos_nonneg_of_mem_Icc
  rw [θ_eq,Series.Cell.θ]
  have hy : z (false,true) ∈ Icc (0:ℝ) 1 := ⟨hz.1 _,hz.2 _⟩
  constructor
  · have a := blend_mono hy (neg_pi_div_two_le_arcsin (rad D.u.tilt.1))
      (neg_pi_div_two_le_arcsin (rad D.u.tilt.2))
    rwa [blend_repeat] at a
  · have a := blend_mono hy (arcsin_le_pi_div_two (rad D.u.tilt.1))
      (arcsin_le_pi_div_two (rad D.u.tilt.2))
    rwa [blend_repeat] at a

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
