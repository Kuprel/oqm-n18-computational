import N18.Radial.ChartSafeInterval

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


structure Anchor where
  c : Interval
  t : Interval
  z : Interval
  l : Interval
  y : Interval

structure Anchor.Holds (A : Anchor) (D : Zone) (v : Point) : Prop where
  c : A.c.Holds (D.c.val v)
  t : A.t.Holds (D.t.val v)
  z : A.z.Holds (D.α.sin.val v)
  l : A.l.Holds (D.α.cos.val v)
  y : A.y.Holds (D.φ.cos.val v)

namespace Anchor

variable (A : Anchor) (a : Bool)

def R := A.t.normal
def P := A.y.normal
def G := A.c.normal
def inv := (one.add ((A.c.flip a).mul A.t)).positive
def U := (A.c.add (A.t.flip a)).mul (A.inv a)
def H := ((A.G.flip a).mul A.R).mul (A.inv a)
def X := (((A.U a).mul A.z).add (((A.H a).mul A.l).mul A.y)).intersect one.sym

variable {A} {D : Zone} {v : Point} (b : A.Holds D v)
    (h : D.Narrow) (hv : v ∈ cube Pair)

include b hv

theorem Holds.R : A.R.Holds (D.R.val v) := by
  rw [D.R_eq hv]
  exact b.t.normal (Real.abs_sin_le_one _)

theorem Holds.P : A.P.Holds (D.φ.sin.val v) := by
  have l : D.φ.val v ∈ Icc D.tile.d D.tile.e := by
    rw [Zone.φ,Jet.affine_val]
    exact Mesh.between D.tile.horiz.le ⟨hv.1 _,hv.2 _⟩
  have e : D.φ.sin.val v = √(1-D.φ.cos.val v^2) := by
    change sin _ = √(1-cos _^2)
    have u : 0 ≤ sin (D.φ.val v) := Real.sin_nonneg_of_nonneg_of_le_pi
      (D.tile.lon₀.trans l.1) (l.2.trans D.tile.lon₁)
    rw [← Real.sin_sq,Real.sqrt_sq u]
  rw [e]
  exact b.y.normal (Real.abs_cos_le_one _)

include h

theorem Holds.G : A.G.Holds (D.root.val v) := by
  rw [D.root_eq]
  exact b.c.normal (h.good v hv).le

theorem Holds.inv : (A.inv a).Holds ((D.denom a).val v)⁻¹ :=
  (one_ok.add ((b.c.flip a).mul b.t)).positive (D.denom_low a h hv)

theorem Holds.U : (A.U a).Holds ((D.U a).val v) := by
  rw [D.U_fraction,div_eq_mul_inv]
  exact (b.c.add (b.t.flip a)).mul (b.inv a h hv)

theorem Holds.H : (A.H a).Holds ((D.H a).val v) := by
  rw [D.H_fraction,div_eq_mul_inv]
  exact (((b.G h hv).flip a).mul (b.R hv)).mul (b.inv a h hv)

theorem Holds.X : (A.X a).Holds ((D.X a).val v) :=
  (((b.U a h hv).mul b.z).add (((b.H a h hv).mul b.l).mul b.y)).inter
    (one_ok.sym (abs_le.mpr (D.X_mem a h.good hv)))

end Anchor
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
