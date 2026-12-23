import N18.Radial.ChartTinyFeatures

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Fixed Fixed.Interval Mesh


def modulus (X : Interval) : Interval :=
  ⟨max 0 (max X.a (-X.b)), max X.b (-X.a)⟩

theorem modulus_ok {X : Interval} {x : ℝ} (h : X.Holds x) :
    (modulus X).Holds |x| := by
  simp only [Holds,modulus,mem_Icc,real_max,real_zero,real_neg]
  rw [abs_eq_max_neg]
  exact ⟨max_le (by rw [← abs_eq_max_neg]; exact abs_nonneg _)
    (max_le_max h.1 (neg_le_neg h.2)),max_le_max h.2 (neg_le_neg h.1)⟩

namespace Circle

def direction (C : Circle) (b : Bool) := if C = .half then !b else b

theorem direction_eq (C : Circle) (b : Bool) :
    sign (C.direction b) = sign b * C.polarity := by
  cases C <;> cases b <;> simp [direction,polarity,sign]

end Circle

namespace Tilt
variable (T : Tilt) (C : Circle) (R : Frame) (b : Bool)

def drift := sign b * C.polarity * (Hats.height R - T.e R * T.t * C.root)

theorem drift_eq :
    T.drift C R b =
      sign b * C.polarity * (T.e R *
        (T.t * (T.xi R - C.root + T.xi R * ((T.c*T.s)*T.k⁻¹) ^ 2)
         + T.rot.w * side (rect T.rot R).1 (rect T.rot R).2)) := by
  have h : T.rot.h * (rect T.rot R).1 =
      T.t * (T.xi R + T.xi R * ((T.c*T.s)*T.k⁻¹) ^ 2) := by
    change T.t/T.k * _ = _
    rw [← T.normalized R]
    have hk := T.k_pos.ne'
    field_simp
    linear_combination -T.t * T.xi R * T.k_sq
  rw [drift,rect_height T.rot R,zCoord,h]
  unfold e
  ring

theorem offset_eq : T.offset C R b = T.c * T.drift C R b := by
  rw [offset,shift,drift]
  ring

end Tilt

namespace Window
variable (W : Window) (C : Circle) (b : Bool)

def radial := W.xi.sub (Series.coefficient C.root)
def radius := modulus (W.radial C)
def drift :=
  let J := (W.c.mul W.s).mul W.ik
  let U := W.t.mul ((W.radial C).add (W.xi.mul (J.mul J)))
  let B := W.E.mul (U.add (W.w.mul W.v))
  let A := W.z.sub ((W.E.mul W.t).mul (Series.coefficient C.root))
  (A.intersect B).flip (C.direction b)
def offset := W.c.mul (W.drift C b)
def branch (a : Bool) := ((W.eps a).flip (C.direction b)).mul (W.radial C)
def lead (a : Bool) := (W.branch C b a).add (W.offset C b)

namespace Holds
variable {W} {T : Tilt} {R : Frame} (g : W.Holds T R)
include g

theorem radial : (W.radial C).Holds (T.xi R - C.root) :=
  g.2.2.1.sub (Series.coefficient_ok _)

theorem radius : (W.radius C).Holds (T.radius C R) := modulus_ok (g.radial C)

theorem drift : (W.drift C b).Holds (T.drift C R b) := by
  have A := g.z.sub ((g.E.mul g.2.1).mul (Series.coefficient_ok C.root))
  have J := (g.1.mul g.s).mul g.ik
  have B := g.E.mul ((g.2.1.mul ((g.radial C).add (g.2.2.1.mul (J.mul J)))).add
    (g.w.mul g.v))
  have p := T.drift_eq C R b
  rw [pow_two] at p
  unfold Tilt.drift at p
  have e : Hats.height R - T.e R * T.t * C.root =
      T.e R * (T.t * (T.xi R - C.root + T.xi R * ((T.c*T.s*T.k⁻¹)*(T.c*T.s*T.k⁻¹))) +
        T.rot.w * side (rect T.rot R).1 (rect T.rot R).2) :=
    mul_left_cancel₀ (by
      have y : (sign b * C.polarity)^2 = 1 := by rw [mul_pow,sign_sq,C.polarity_sq,one_mul]
      exact fun h => by rw [h] at y; norm_num at y) p
  rw [← e] at B
  have k := (A.inter B).flip (C.direction b)
  rw [Circle.direction_eq] at k
  exact k

theorem offset : (W.offset C b).Holds (T.offset C R b) := by
  rw [T.offset_eq]
  exact g.1.mul (g.drift C b)

theorem branch (a : Bool) : (W.branch C b a).Holds (T.branch C R b a) := by
  have h := (g.eps a).flip (C.direction b)
  rw [Circle.direction_eq] at h
  exact h.mul (g.radial C)

theorem lead (a : Bool) :
    (W.lead C b a).Holds (sign b * C.polarity * T.lead C R a) := by
  rw [Tilt.lead,mul_add,← mul_assoc]
  exact (g.branch C b a).add (g.offset C b)

end Holds
end Window

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
