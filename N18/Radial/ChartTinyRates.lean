import N18.Radial.ChartTinyRoots

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Real Mesh


/-- A response polynomial with the sign and parity information already
checked for the corresponding profile. -/
structure Source where
  data : Ball.Data
  law : Profile
  signs : data.Signs
  parity : data.parity = true
  eqn : law.shape = data.model signs

namespace Source
def read {p : Ball.Data} {m : ℕ} (ht : p.transforms = true)
    (hf : (p.checkSigns m && p.parity) = true) : Source :=
  ⟨p,makeProfile ht hf,Data.signs ((Bool.and_eq_true _ _).mp hf).1,
    ((Bool.and_eq_true _ _).mp hf).2,rfl⟩

open Records
def first (t : ℝ) : Source :=
  if 99/100 ≤ t then read polar_transforms polar_fields else read low_transforms low_fields
def inner := read high_transforms high_fields
def outer := read outer_transforms outer_fields

theorem first_eq (t : ℝ) : (first t).law = Chart.initial t := by
  unfold first Chart.initial
  split <;> rfl
end Source

namespace Tilt
variable (T : Tilt) (C : Circle) (R : Frame) (a : Bool)

def localSlope (S : Source) :=
  C.slope S.data (T.star R a) (Hats.height R) (axial T.c T.t a) (T.eps R a)

def shift := T.c * (Hats.height R - T.e R * T.t * C.root)
def lead := T.eps R a * (T.xi R - C.root) + T.shift C R
def mix (d : ℝ) := (1 - T.c/d) / T.den a
def rate (S : Source) (d : ℝ) :=
  T.mix a d * T.localSlope C R a (Source.first T.t) + (1-T.mix a d)*T.localSlope C R a S

theorem mix_range {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hc : T.c ≤ d) :
    T.mix a d ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hc)) (T.den_pos a).le,
    (div_le_one (T.den_pos a)).mpr ((sub_le_sub_left ?_ 1).trans (T.den_ge a))⟩
  exact (le_div_iff₀ hd).mpr (mul_le_of_le_one_right T.bias.1 hd')

theorem lead_eq : T.lead C R a =
    T.eps R a * (T.star R a - C.root) * T.den a := by
  rw [mul_assoc,mul_sub_right_distrib,star,div_mul_cancel₀ _ (T.den_pos a).ne']
  unfold lead shift den
  have e : T.eps R a * sign a = T.e R := by
    rw [eps,mul_right_comm,← sq,sign_sq,one_mul]
  linear_combination -(T.c * Hats.height R) * T.eps_sq R a +
    T.c * T.t * (C.root : ℝ) * e

theorem channel_eq (hR : Interior R) (S : Source) :
    channel S.law.shape C.straight T.c T.t a (latitude R) (longitude R) =
      T.eps R a * C.polarity * (T.star R a - C.root) * T.localSlope C R a S := by
  rw [S.eqn,channel,T.coord_eq hR,latitude_eq]
  exact C.factorization S.signs S.parity _ _ _ (T.eps_sq R a)

theorem rate_eq (S : Source) {d : ℝ} (hd : d ≠ 0) :
    T.rate C R a S d * T.den a =
      (1-T.c/d) * T.localSlope C R a (Source.first T.t) +
      T.c/d*(1+sign a*d*T.t) * T.localSlope C R a S := by
  have e : T.mix a d * T.den a = 1-T.c/d := div_mul_cancel₀ _ (T.den_pos a).ne'
  have g : (1-T.mix a d) * T.den a = T.c/d*(1+sign a*d*T.t) := by
    rw [sub_mul,e,den]
    field_simp
    ring
  unfold rate
  linear_combination T.localSlope C R a (Source.first T.t) * e + T.localSlope C R a S * g

theorem raw_eq (hR : Interior R) (S : Source) {d : ℝ} (hd : d ≠ 0) :
    raw (Chart.initial T.t).shape S.law.shape C.straight d (T.c/d) T.c T.t a
      (latitude R) (longitude R) =
      C.polarity * T.lead C R a * T.rate C R a S d := by
  rw [← Source.first_eq T.t,raw,T.channel_eq C R a hR,T.channel_eq C R a hR,T.lead_eq]
  linear_combination -(T.eps R a * C.polarity * (T.star R a - C.root)) * T.rate_eq C R a S hd

theorem surface_eq (hR : Interior R) (S : Source) {d : ℝ} (hd : d ≠ 0) (b : Bool) :
    surface S.law d T.c T.t C.straight b (latitude R) (longitude R) =
      max 0 (sign b * (C.polarity * T.lead C R true * T.rate C R true S d)) +
      max 0 (sign b * (C.polarity * T.lead C R false * T.rate C R false S d)) := by
  rw [surface,density,T.raw_eq C R true hR S hd,T.raw_eq C R false hR S hd]

end Tilt

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
