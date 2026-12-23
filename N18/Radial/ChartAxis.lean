import N18.Radial.MeshPartition

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh Real Threshold

theorem cap_x {R : Frame} (h : Interior R) :
    (capAxis R).x = cos (latitude R) * cos (longitude R) := by
  have hv : |zed R| < 1 := h.height.2
  obtain ⟨u,v⟩ := abs_lt.mp hv
  have z₀ : 0 < 1-zed R^2 := by nlinarith [mul_pos (sub_pos.mpr v) (sub_pos.mpr u)]
  have hz : Real.sqrt (1-zed R^2) ≠ 0 := (sqrt_pos.mpr z₀).ne'
  rw [longitude_eq,latitude,cos_arcsin,Hats.height,sq_abs,Phase.x,Phase.slope,capAxis]
  split <;> simp only [negAxis,axis] <;> field_simp

def axial (c t : ℝ) (a : Bool) := (c + sign a*t)/(1 + sign a*c*t)
def transverse (c t : ℝ) (a : Bool) :=
  sign a*sqrt (1-c^2)*sqrt (1-t^2)/(1 + sign a*c*t)
def coord (c t : ℝ) (a : Bool) (α φ : ℝ) :=
  axial c t a*sin α + transverse c t a*cos α*cos φ

variable {p t : ℝ} (hp : 1/2 ≤ p) (h' : p < 1) (ht : t ∈ Icc (0:ℝ) 1)

theorem components (a : Bool) :
    (conditional hp h' (tilt t ht) a).z = axial (bias p) t a ∧
    (conditional hp h' (tilt t ht) a).x = transverse (bias p) t a ∧
    (conditional hp h' (tilt t ht) a).y = 0 := by
  rcases hp.eq_or_lt with h|h
  · have hh : bias p = 0 := by unfold bias; linarith
    rw [conditional,dif_neg (not_lt_of_ge h.ge)]
    simp [tilt,axial,transverse,hh]
  · have ha : 0 ≤ scale p := by unfold scale; positivity
    have e : sqrt (1-bias p^2) = scale p := by
      rw [← scale_sq h h',sqrt_sq ha]
    rw [conditional,dif_pos h]
    simp [steer,tilt,axial,transverse,den,e]

theorem projection {R : Frame} (hR : Interior R) (a : Bool) :
    dot (conditional hp h' (tilt t ht) a) (capAxis R) =
      coord (bias p) t a (latitude R) (longitude R) := by
  obtain ⟨hz,hx,hy⟩ := components hp h' ht a
  rw [dot,hz,hx,hy,cap_x hR,cap_height,coord,latitude_eq,Hats.height]
  ring
end Chart
end
end N18.Interpolation.LabelLaw.Ball
