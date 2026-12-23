import N18.Radial.ChartFirstInlandMark
import N18.Radial.ChartFirstInlandBoundsProof

namespace N18.Radial.TinyNative.Delta.Quick.Mark

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge)

set_option maxHeartbeats 500000

theorem factor : radix = (width:ℤ) * step := by decide

theorem dot_small (x y : ℕ) (v : Row ℤ) (hv : 0 ≤ (Bounds.limits v).lo) :
    (dot x y v : ℤ) * (width * (width:ℤ)) ≤
      (x:ℤ)*x*v.get 0 + ((x:ℤ)*y+(x:ℤ)*y)*v.get 1 + (y:ℤ)*y*v.get 2 := by
  simp only [Bounds.limits,le_min_iff] at hv
  let z := x*y
  let a := x*x*(v.get 0).toNat + (z+z)*(v.get 1).toNat + y*y*(v.get 2).toNat
  have h : dot x y v * (width*width) ≤ a :=
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self a _)
  have h' : ((dot x y v * (width*width):ℕ):ℤ) ≤ (a:ℤ) := by exact_mod_cast h
  simpa only [a,z,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hv.2.1,
    Int.toNat_of_nonneg hv.2.2.1,Int.toNat_of_nonneg hv.2.2.2] using h'

def first (l : ℤ) := (2199023255552-l.toNat)/step
def last (l : ℤ) := l.toNat/step

theorem dot_le {l : ℤ} (h : 0 ≤ l) (hl : l ≤ radix) (r : ℤ)
    (v : Row ℤ) (hv : 0 ≤ (Bounds.limits v).lo) :
    (dot (first l) (last l) v : ℤ)*sq ≤ price l r v := by
  let x := first l
  let y := last l
  have hx : (x:ℤ)*step ≤ radix-l := by
    unfold x first step
    change l ≤ 2199023255552 at hl
    change _ ≤ 2199023255552-l
    push_cast
    omega
  have hy : (y:ℤ)*step ≤ l := by unfold y last step; push_cast; omega
  have hz := sub_nonneg.mpr hl
  have d := dot_small x y v hv
  simp only [Bounds.limits,le_min_iff] at hv
  apply le_max_of_le_left
  calc
    _ = (dot x y v : ℤ) * (width * (width:ℤ)) * ((step:ℤ)*step) := by
      rw [sq,factor]
      ring
    _ ≤ ((x:ℤ)*x*v.get 0 + ((x:ℤ)*y+(x:ℤ)*y)*v.get 1 + (y:ℤ)*y*v.get 2) *
          ((step:ℤ)*step) := mul_le_mul_of_nonneg_right d (by positivity)
    _ = ((x:ℤ)*step)*((x:ℤ)*step)*v.get 0 +
          ((x:ℤ)*step*((y:ℤ)*step)+(x:ℤ)*step*((y:ℤ)*step))*v.get 1 +
          ((y:ℤ)*step)*((y:ℤ)*step)*v.get 2 := by ring
    _ ≤ (radix-l)*(radix-l)*v.get 0 + ((radix-l)*l+(radix-l)*l)*v.get 1 + l*l*v.get 2 := by
      have xy := mul_le_mul hx hy (by positivity) hz
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul hx hx (by positivity) hz) hv.2.1)
        (mul_le_mul_of_nonneg_right (add_le_add xy xy) hv.2.2.1))
        (mul_le_mul_of_nonneg_right (mul_le_mul hy hy (by positivity) h) hv.2.2.2)
    _ = _ := by unfold pair; ring

theorem dot_cap (x y : ℕ) (v : Row ℤ) :
    (dot x y v : ℤ) ≤ 100*radix := by
  have h : dot x y v ≤ 100*2199023255552 := min_le_left _ _
  change _ ≤ 100*2199023255552
  exact_mod_cast h

end N18.Radial.TinyNative.Delta.Quick.Mark
