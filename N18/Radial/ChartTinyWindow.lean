import N18.Radial.ChartTinySlopes

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Real Fixed Fixed.Interval Mesh


theorem Tilt.k_low (T : Tilt) : 93/100 ≤ T.k := by
  have h := T.k_sq
  rw [mul_pow,T.s_sq] at h
  nlinarith only [h,T.k_pos,T.bias.1,T.bias.2,sq_nonneg (T.c*T.t)]

theorem Tilt.den_low (T : Tilt) (a : Bool) : 93/100 ≤ T.den a := by
  linarith only [T.den_ge a,T.bias.2]

theorem Tilt.normalized (T : Tilt) (R : Frame) :
    T.xi R * T.k⁻¹ = (rect T.rot R).1 := by
  rw [xi,mul_comm T.k, mul_assoc,mul_inv_cancel₀ T.k_pos.ne',mul_one]

/-- Tilt, bias, longitudinal cosine and projection interval for a single
rectangle. All enclosures are independent of the particular label. -/
structure Window where
  c : Interval
  t : Interval
  xi : Interval
  lon : Interval

namespace Window

variable (W : Window)
def Holds (T : Tilt) (R : Frame) :=
  W.c.Holds T.c ∧ W.t.Holds T.t ∧ W.xi.Holds (T.xi R) ∧
    W.lon.Holds (Real.cos (π*(rect T.rot R).2))

def s := W.t.normal
def u := W.c.normal.mul W.s
def k := (W.c.mul W.s).normal
def ik := W.k.positive
def h := W.t.mul W.ik
def w := W.u.mul W.ik
def r := (W.xi.mul W.ik).clamp
def v := W.r.normal.mul W.lon
def Z := (W.h.mul W.r).add (W.w.mul W.v)
def X := (W.w.mul W.r).sub (W.h.mul W.v)
def E := if 0 < W.Z.a then one else if W.Z.b < 0 then one.opp else one.sym
def z := (W.E.mul W.Z).clamp
def eps (a : Bool) := W.E.flip a
def invDen (a : Bool) := (one.add ((W.c.flip a).mul W.t)).positive
def star (a : Bool) :=
  ((W.xi.add (((W.eps a).mul W.c).mul W.z)).mul (W.invDen a)).intersect one.sym
def ax (a : Bool) := (W.c.add (W.t.flip a)).mul (W.invDen a)
def mix (a : Bool) (D : Interval) := (one.sub (W.c.mul D)).mul (W.invDen a)
def slope (P Q : Slopes) (C : Circle) (a : Bool) (D : Interval) :=
  Slopes.merged P Q C (W.star a) W.z (W.ax a) (W.eps a) (W.mix a D)

namespace Holds
variable {W} {T : Tilt} {R : Frame} (g : W.Holds T R)
include g

theorem s : W.s.Holds T.s :=
  g.2.1.normal (by rw [abs_of_nonneg T.tilt.1]; exact T.tilt.2)

theorem u : W.u.Holds T.u :=
  (g.1.normal (by rw [abs_of_nonneg T.bias.1]; linarith only [T.bias.2])).mul g.s

theorem k : W.k.Holds T.k := by
  have hs : T.s ≤ 1 := by nlinarith only [T.s_sq,sq_nonneg T.t]
  have hc := mul_le_of_le_one_right T.bias.1 hs
  exact (g.1.mul g.s).normal (by rw [abs_of_nonneg (mul_nonneg T.bias.1 (show 0 ≤ T.s from sqrt_nonneg _))]
                                 linarith only [T.bias.2,hc])

theorem ik : W.ik.Holds T.k⁻¹ := g.k.positive T.k_low

theorem h : W.h.Holds T.rot.h := by
  change W.h.Holds (T.t/T.k)
  rw [div_eq_mul_inv]
  exact g.2.1.mul g.ik

theorem w : W.w.Holds T.rot.w := by
  change W.w.Holds (T.u/T.k)
  rw [div_eq_mul_inv]
  exact g.u.mul g.ik

theorem r : W.r.Holds (rect T.rot R).1 := by
  have v := g.2.2.1.mul g.ik
  rw [T.normalized R] at v
  exact v.clamp (rect_range _ _).1

theorem v : W.v.Holds (side (rect T.rot R).1 (rect T.rot R).2) := by
  have e := (rect_range T.rot R).1
  exact (g.r.normal (by rw [abs_of_nonneg e.1]; exact e.2)).mul g.2.2.2

theorem Z : W.Z.Holds (zCoord T.rot (rect T.rot R).1 (rect T.rot R).2) :=
  (g.h.mul g.r).add (g.w.mul g.v)

theorem X : W.X.Holds (xCoord T.rot (rect T.rot R).1 (rect T.rot R).2) := by
  rw [xCoord,show T.rot.ε = 1 by rfl,one_mul]
  exact (g.w.mul g.r).sub (g.h.mul g.v)

theorem E : W.E.Holds (T.e R) := by
  have h₀ : 0 ≤ T.e R * zCoord T.rot (rect T.rot R).1 (rect T.rot R).2 := by
    rw [Tilt.e,← rect_height]
    exact abs_nonneg _
  have he := sq_eq_one_iff.mp (T.e_sq R)
  unfold Window.E
  split
  · next h =>
    have hh : 0 < real W.Z.a := div_pos (by exact_mod_cast h) unit_cast
    rcases he with e|e
    · rw [e]; exact one_ok
    · rw [e] at h₀
      linarith only [h₀,g.Z.1,hh]
  split
  · next h =>
    have hh : real W.Z.b < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) unit_cast
    rcases he with e|e
    · rw [e] at h₀
      linarith only [h₀,g.Z.2,hh]
    · rw [e]; exact one_ok.opp
  exact one_ok.sym (by rcases he with e|e <;> simp [e])

theorem z : W.z.Holds (Hats.height R) := by
  have h := g.E.mul g.Z
  rw [Tilt.e,← rect_height] at h
  exact h.clamp ⟨abs_nonneg _,zed_bound R⟩

theorem eps (a : Bool) : (W.eps a).Holds (T.eps R a) := g.E.flip a

theorem invDen (a : Bool) : (W.invDen a).Holds (T.den a)⁻¹ :=
  (one_ok.add ((g.1.flip a).mul g.2.1)).positive (T.den_low a)

theorem star (hR : Interior R) (a : Bool) : (W.star a).Holds (T.star R a) := by
  refine Interval.Holds.inter ?_ (one_ok.sym (T.star_range hR a))
  rw [Tilt.star,div_eq_mul_inv]
  exact (g.2.2.1.add (((g.eps a).mul g.1).mul g.z)).mul (g.invDen a)

theorem ax (a : Bool) : (W.ax a).Holds (axial T.c T.t a) := by
  rw [axial,div_eq_mul_inv]
  exact (g.1.add (g.2.1.flip a)).mul (g.invDen a)

theorem mix (a : Bool) {D : Interval} {d : ℝ} (hd : D.Holds d⁻¹) :
    (W.mix a D).Holds (T.mix a d) := by
  simp only [Tilt.mix,div_eq_mul_inv]
  exact (one_ok.sub (g.1.mul hd)).mul (g.invDen a)

theorem slope (hR : Interior R) (C : Circle) (a : Bool) (S : Source)
    {D : Interval} {d : ℝ} (hd : D.Holds d⁻¹) :
    (W.slope (Slopes.pack C (Source.first T.t).data) (Slopes.pack C S.data) C a D).Holds
      (T.rate C R a S d) :=
  Slopes.merged_ok T C hR a S d (g.star hR a) g.z (g.ax a) (g.eps a) (g.mix a hd)

end Holds
end Window

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
