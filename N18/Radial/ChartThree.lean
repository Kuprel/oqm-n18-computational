import N18.Radial.ChartPolynomial

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


structure Three where
  base : Power.P
  lat : Power.P
  axis : Power.P

namespace Three

def ofData (d : Ball.Data) (s : Bool) : Three :=
  if s then ⟨d.R,Power.scale (-1) d.V,Power.sub (0::d.V) d.U⟩ else ⟨d.K,d.L,[]⟩

def eval (v : Three) (x z u : ℝ) :=
  Power.val x v.base + z*Power.val x v.lat + u*Power.val x v.axis

theorem channel_eq (d : Ball.Data) (hd : d.Signs) (s : Bool) (c t : ℝ)
    (a : Bool) (α φ : ℝ) :
    channel (d.model hd) s c t a α φ =
      (ofData d s).eval (coord c t a α φ) (sin α) (axial c t a) := by
  cases s <;> simp only [channel,Ball.Data.model,ofData,Bool.false_eq_true,if_false,if_true,eval,
    Power.val_scale,Power.val_sub,Power.val,Rat.cast_zero,Rat.cast_neg,Rat.cast_one] <;> ring

end Three

namespace Zone
variable (D : Zone) (a : Bool) (d : ℝ)

def fraction := D.c.scale d⁻¹
def cross := (D.c.scale (sign a)).mul D.t

def mix (p q : Power.P) :=
  (((Jet.const 1).sub (D.fraction d)).mul (Poly.atJet p (D.X a))).add
    (((D.fraction d).add (D.cross a)).mul (Poly.atJet q (D.X a)))

def combined (p q : Three) :=
  ((D.mix a d p.base q.base).add (D.α.sin.mul (D.mix a d p.lat q.lat))).add
    ((D.U a).mul (D.mix a d p.axis q.axis))

theorem mix_ok (h : D.Good) (p q : Power.P) : (D.mix a d p q).Smooth :=
  (((Jet.const_ok _).sub (D.c_ok.scale _)).mul (Poly.smooth _ (D.X_ok a h))).add
    (((D.c_ok.scale _).add ((D.c_ok.scale _).mul D.t_ok)).mul (Poly.smooth _ (D.X_ok a h)))

theorem combined_ok (h : D.Good) (p q : Three) : (D.combined a d p q).Smooth :=
  ((D.mix_ok a d h _ _).add (D.α_ok.sin.mul (D.mix_ok a d h _ _))).add
    ((D.U_ok a h).mul (D.mix_ok a d h _ _))

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
