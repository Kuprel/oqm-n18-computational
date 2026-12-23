import N18.Radial.ChartLatitudeFocusFree

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

/-- A signed projection with the source hemisphere fixed while the
axis rotates. This sign convention works on the equator as well. -/
def ray (D : Rotation) (R : Frame) := orient (zed R) * D.along R

theorem ray_eq (D : Rotation) (R : Frame) :
    ray D R = foldSign D R * (rect D R).1 := by
  change orient (zed R) * D.along R =
    orient (D.along R) * orient (zed R) * |D.along R|
  rw [← orient_mul]
  linear_combination -orient (zed R) * D.along R * orient_sq (D.along R)

theorem ray_star (T : Tilt) (a : Bool) (R : Frame) :
    ray (T.starRotation a) R = T.e R * T.star R a :=
  (ray_eq _ _).trans (T.star_folded R a)

def flux (C : Circle) (b : Bool) (e : ℝ) (D : Rotation) (R : Frame) :=
  sign b * C.polarity * (ray D R - e * C.root)

theorem flux_ends (T : Tilt) (C : Circle) (b a : Bool) (R : Frame) :
    flux C b (T.e R) (T.starRotation a) R * T.den a =
      sign b * C.polarity * T.e R * (T.xi R - C.root) +
        sign a * T.offset C R b := by
  rw [flux,ray_star,Tilt.star,Tilt.offset,Tilt.shift]
  have h := (T.den_pos a).ne'
  rw [mul_assoc,sub_mul,mul_assoc (T.e R) (_ / _) (T.den a),div_mul_cancel₀ _ h]
  rw [Tilt.eps,Tilt.den]
  linear_combination sign b * C.polarity * sign a * T.c * Hats.height R * T.e_sq R

theorem flux_bound (T : Tilt) (C : Circle) (b : Bool) (R : Frame) :
    |sign b * C.polarity * T.e R * (T.xi R - C.root)| = T.radius C R := by
  have g : |sign b * C.polarity * T.e R| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,mul_pow,mul_pow,sign_sq,Circle.polarity_sq,T.e_sq]
    norm_num
  rw [abs_mul,g,one_mul,Tilt.radius]

def crosses (D E : Rotation) : Set Table :=
  {x | ∃ (C : Circle) (b : Bool) (e : ℝ), e^2 = 1 ∧
    (C.straight,b) ≠ (true,true) ∧ x = tag C.straight b x.1.1 ∧
    0 ≤ flux C b e D x.1.1 ∧ flux C b e E x.1.1 ≤ 0}

theorem removed_cross (T : Tilt) :
    removed T ⊆ crosses (T.starRotation false) (T.starRotation true) := by
  rintro x ⟨B,_,hB,hx,hy,ha⟩
  refine ⟨B.C,B.b,T.e x.1.1,T.e_sq _,hB,hx,?_,?_⟩
  · apply nonneg_of_mul_nonneg_left _ (T.den_pos false)
    rw [flux_ends]
    have g := (abs_le.mp (flux_bound T B.C B.b x.1.1).le).1
    rw [B.radius T _ hy.1] at g
    rw [show sign false = -1 by rfl]
    linarith only [ha,g]
  · apply nonpos_of_mul_nonpos_left _ (T.den_pos true)
    rw [flux_ends]
    have g := (abs_le.mp (flux_bound T B.C B.b x.1.1).le).2
    rw [B.radius T _ hy.1] at g
    rw [show sign true = 1 by rfl]
    linarith only [ha,g]

theorem crosses_split (D M E : Rotation) :
    crosses D E ⊆ crosses D M ∪ crosses M E := by
  rintro x ⟨C,b,e,he,hB,hx,hl,hr⟩
  rcases le_total (flux C b e M x.1.1) 0 with h|h
  · exact Or.inl ⟨C,b,e,he,hB,hx,hl,h⟩
  exact Or.inr ⟨C,b,e,he,hB,hx,h,hr⟩

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
