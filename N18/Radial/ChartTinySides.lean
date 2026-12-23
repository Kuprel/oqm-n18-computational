import N18.Radial.ChartTinyBlock

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


def vertical (D : Curvature.Rotation) (s b : Bool) (i : KeyId) (z : ℝ × ℝ) :=
  Bank.hat i s b |zCoord D z.1 z.2|

theorem vertical_range (D : Curvature.Rotation) (s b : Bool) (i : KeyId) (z : ℝ × ℝ) :
    vertical D s b i z ∈ Icc 0 1 := by
  unfold vertical Bank.hat
  dsimp only
  split
  · exact Hats.hat_range (Lattice.hats i) _
  exact ⟨le_rfl,zero_le_one⟩

theorem vertical_meas (D : Curvature.Rotation) (s b : Bool) (i : KeyId) :
    Measurable (vertical D s b i) := by
  unfold vertical Bank.hat
  dsimp only
  split
  · exact (Hats.hat_cont _ _ _).measurable.comp (by unfold zCoord side; fun_prop)
  exact measurable_const

theorem vertical_eq (D : Curvature.Rotation) (s b : Bool) (i : KeyId) (R : Frame) :
    vertical D s b i (rect D R) = Bank.hat i s b (Hats.height R) := by
  have hz : |zCoord D (rect D R).1 (rect D R).2| = Hats.height R := by
    rw [rect_z,abs_mul,Cap.unit_abs (orient_sq _),one_mul]
    rfl
  rw [vertical,hz]

namespace Cell
variable (J : Cell) (B : Ring)

def roof := canopy B.C.straight B.b (J.deep B) (J.light B) (814/100000)

theorem roof_ok {T : Tilt} (h : Near T) {R : Frame} (g : J.active B T R) (i : KeyId) :
    let D := vertical T.rot B.C.straight B.b i
    D (rect T.rot R)+D ((rect T.rot R).1,1-(rect T.rot R).2) ≤ 2*(J.roof B i:ℝ) := by
  have hx := J.centres B h g
  have h0 : 0 ≤ T.rot.h * (rect T.rot R).1 :=
    mul_nonneg (div_nonneg T.tilt.1 T.k_pos.le) (rect_range _ _).1.1
  have ht : |T.rot.w * side (rect T.rot R).1 (rect T.rot R).2| ≤
      ((814/100000:ℚ):ℝ) := by
    rw [abs_mul,abs_of_nonneg h.axis.1]
    push_cast
    exact (mul_le_of_le_one_right h.axis.1 (Near.cosine _)).trans h.axis.2
  have e (x y : ℝ) : zCoord T.rot x (1-y) = T.rot.h*x - T.rot.w*side x y := by
    rw [zCoord,side,side,mul_sub,mul_one,Real.cos_pi_sub]
    ring
  dsimp only [vertical,roof]
  rw [e,zCoord]
  exact canopy_ok _ _ hx h0 ht i

theorem shape_ok {T : Tilt} (h : Near T) {R : Frame} (hR : Interior R)
    (g : J.active B T R) (i : Axis) :
    Cap.mid i (tag B.C.straight B.b R) ≤
      vertical T.rot B.C.straight B.b i.1 (rect T.rot R) *
        (Cap.wave i (rect T.rot R).2 + allowance (J.high B)) := by
  have hn := (vertical_range T.rot B.C.straight B.b i.1 (rect T.rot R)).1
  rw [Cap.mid_eq _ _ _ hR,← vertical_eq T.rot]
  have hv := J.heights B h g
  exact mul_le_mul_of_nonneg_left (wave_bound h R i hv.1.2 hv.2) hn

end Cell

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
