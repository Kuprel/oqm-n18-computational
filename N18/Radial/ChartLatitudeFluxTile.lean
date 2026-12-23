import N18.Radial.ChartLatitudeStride

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

namespace Stride

theorem align_root {D E : Rotation} {a b : ℝ} (h : Stride D E a b)
    {C : Circle} {g : Bool} {R : Frame} {e : ℝ} (he : e^2 = 1)
    (hl : 0 ≤ flux C g e D R) (hr : flux C g e E R ≤ 0) :
    e * C.root = foldSign D R * C.root := by
  have hc : |ray D R - e * C.root| < 1/4 := by
    have hv := (h.coarse hr).trans_lt h.short
    have hd : |sign g * C.polarity| = 1 := by
      rw [← Real.sqrt_sq_eq_abs,mul_pow,sign_sq,Circle.polarity_sq,one_mul,Real.sqrt_one]
    rw [← abs_of_nonneg hl,flux,abs_mul,hd,one_mul] at hv
    exact hv
  have hp : (C.root:ℝ) = 0 ∨ (1/4:ℝ) ≤ C.root := by
    cases C <;> norm_num [Circle.root]
  rcases hp with hp|hp
  · rw [hp,mul_zero,mul_zero]
  rw [ray_eq] at hc
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hc
  rcases sq_eq_one_iff.mp he with he|he <;>
    rcases sq_eq_one_iff.mp (fold_sq D R) with hf|hf <;>
    rw [he,hf] at h₁ h₂ ⊢ <;> first | rfl | linarith only [h₁,h₂,hp,(rect_range D R).1.1]

end Stride

structure Tile where
  C : Circle
  g : Bool
  j : Bool
  deriving DecidableEq

namespace Tile
variable (z : Tile)

def dir := sign z.g * z.C.polarity * sign z.j
def y (D : Rotation) (R : Frame) := z.dir * ((rect D R).1-z.C.root)

theorem dir_sq : z.dir ^ 2 = 1 := by
  simp only [dir,mul_pow,sign_sq,Circle.polarity_sq,one_mul]

def all : List Tile := [Circle.axis,.zero,.half,.outer].flatMap fun C =>
  [true,false].flatMap fun g =>
    if (C.straight,g) = (true,true) then [] else [⟨C,g,true⟩,⟨C,g,false⟩]

theorem member (h : (z.C.straight,z.g) ≠ (true,true)) : z ∈ all := by
  rcases z with ⟨C,g,j⟩
  unfold all
  refine List.mem_flatMap.mpr ⟨C,by cases C <;> simp, List.mem_flatMap.mpr
    ⟨g,by cases g <;> simp,?_⟩⟩
  rw [if_neg h]
  cases j <;> simp

def region (D : Rotation) (a b : ℝ) := {x : Table | x = tag z.C.straight z.g x.1.1 ∧
    Interior x.1.1 ∧ foldSign D x.1.1 = sign z.j ∧
    z.y D x.1.1 ∈ Icc (0:ℝ) (a+b) ∧
    z.y D x.1.1 ≤ a + b * max 0
      (-z.dir * side (rect D x.1.1).1 (rect D x.1.1).2)}

end Tile

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
