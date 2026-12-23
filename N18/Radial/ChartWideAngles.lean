import N18.Radial.ChartSizeDiff

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


namespace Anchor
variable {A : Anchor} {W : Sizes} {D : Zone} {v y : Point}
    (b : A.Holds D v) (s : W.Holds D) (h : D.Narrow)
    (hv : v ∈ cube Pair) (hy : y ∈ cube Pair)


def wide (A : Anchor) (W : Sizes) : Anchor where
  c := A.c.near (point W.c.b)
  t := (A.t.near (point W.θ.b)).clamp
  z := (A.z.near (point W.α.b)).clamp
  l := (A.l.near (point W.α.b)).clamp
  y := A.y.near (point W.φ.b)

def sine (A : Anchor) (W : Sizes) := A.P.near (point W.φ.b)
def cosine (A : Anchor) (W : Sizes) := (A.R.near (point W.θ.b)).clamp

theorem latitude {D : Zone} {y : Point} (hy : y ∈ cube Pair) :
    D.α.val y ∈ Icc (0:ℝ) (π/2) := by
  have k : D.α.val y ∈ Icc D.tile.a D.tile.b := by
    rw [Zone.α,Jet.affine_val]
    exact Mesh.between D.tile.vert.le ⟨hy.1 _,hy.2 _⟩
  exact ⟨D.tile.lat.lo.trans k.1,k.2.trans D.tile.lat.hi⟩

theorem latitude_cos {D : Zone} {y : Point} (hy : y ∈ cube Pair) :
    0 ≤ cos (D.α.val y) :=
  Real.cos_nonneg_of_mem_Icc ⟨(by linarith only [(latitude (D:=D) hy).1,pi_pos]),
    (latitude hy).2⟩

theorem tilt_nonneg {D : Zone} {y : Point} (hy : y ∈ cube Pair) :
    0 ≤ D.t.val y := by
  change 0 ≤ sin (D.θ.val y)
  rw [Zone.θ_eq,Chart.Series.Cell.θ]
  have e (i : ℕ) : 0 ≤ Chart.Series.angle i :=
    Real.arcsin_nonneg.mpr (by unfold Mesh.rad; positivity)
  have u : y (false,true) ∈ Icc (0:ℝ) 1 := ⟨hy.1 _,hy.2 _⟩
  apply Real.sin_nonneg_of_nonneg_of_le_pi (blend_nonneg u.1 u.2 (e _) (e _))
  have g := Mesh.blend_mono u (Real.arcsin_le_pi_div_two (Mesh.rad D.u.tilt.1))
    (Real.arcsin_le_pi_div_two (Mesh.rad D.u.tilt.2))
  rw [Mesh.blend_repeat] at g
  exact g.trans (by linarith only [Real.pi_pos])

include b s hv hy

theorem Holds.sine : (A.sine W).Holds (D.φ.sin.val y) :=
  (b.P hv).near (point_ok W.φ.b) ((Real.abs_sin_sub_sin_le _ _).trans (s.delta_p hv hy))
    (Real.abs_sin_le_one _)

theorem Holds.cosine : (A.cosine W).Holds (D.R.val y) :=
  ((b.R hv).near (point_ok W.θ.b) ((Real.abs_cos_sub_cos_le _ _).trans (s.delta_t hv hy))
    (Real.abs_cos_le_one _)).clamp ⟨D.cos_nn hy,Real.cos_le_one _⟩

include h

theorem Holds.wide : (A.wide W).Holds D y := by
  have l := latitude (D:=D) hy
  exact ⟨b.c.near (point_ok W.c.b) (s.delta_c hv hy) (h.good y hy).le,
    (b.t.near (point_ok W.θ.b) ((Real.abs_sin_sub_sin_le _ _).trans (s.delta_t hv hy))
      (Real.abs_sin_le_one _)).clamp ⟨tilt_nonneg hy,Real.sin_le_one _⟩,
    (b.z.near (point_ok W.α.b) ((Real.abs_sin_sub_sin_le _ _).trans (s.delta_a hv hy))
      (Real.abs_sin_le_one _)).clamp ⟨Real.sin_nonneg_of_nonneg_of_le_pi l.1
        (by linarith only [l.2,pi_pos]),Real.sin_le_one _⟩,
    (b.l.near (point_ok W.α.b) ((Real.abs_cos_sub_cos_le _ _).trans (s.delta_a hv hy))
      (Real.abs_cos_le_one _)).clamp ⟨latitude_cos hy,Real.cos_le_one _⟩,
    b.y.near (point_ok W.φ.b) ((Real.abs_cos_sub_cos_le _ _).trans (s.delta_p hv hy))
      (Real.abs_cos_le_one _)⟩

end Anchor
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
