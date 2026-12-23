import N18.Radial.RingPower
import N18.Radial.AzimuthMoment
import Mathlib.Data.Nat.Choose.Sum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Finset

def vertical (k : Bool) (p n : ℕ) : ℚ :=
  ∑ j ∈ range (p+1), ((-1:ℚ)^j*p.choose j)*atom k (n+2*j)

def mixed (k : Bool) (m n : ℕ) : ℚ :=
  cosine m * vertical k (m/2) n

theorem vertical_expansion (k : Bool) (p n : ℕ) (z : ℝ) :
    (1-z^2)^p * alternating k n z =
      ∑ j ∈ range (p+1), ((-1:ℝ)^j*p.choose j)*alternating k (n+2*j) z := by
  rw [show (1:ℝ)-z^2=(-1)*z^2+1 by ring,add_pow,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_pow,one_pow,alternating,pow_add,pow_mul]
  ring

theorem vertical_eval (k : Bool) (p n : ℕ) :
    (∫ R, (1-(zed R)^2)^p * alternating k n (zed R) ∂uniform) =
      (vertical k p n : ℝ) := by
  simp_rw [vertical_expansion]
  rw [integral_finsetSum _ (fun j _ => (alternating_int k (n+2*j)).const_mul
    ((-1:ℝ)^j*p.choose j))]
  unfold vertical
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,atom_eval]

theorem mixed_eval (k : Bool) (m n : ℕ) :
    (∫ R, (east R)^m*alternating k n (zed R) ∂uniform) = (mixed k m n:ℝ) := by
  change moment m (alternating k n) = _
  rw [formula m (alternating_int k n),vertical_eval,mixed,Rat.cast_mul]

def test (k : Bool) (n : ℕ) (s t : ℝ) :=
  ∫ R, (s*east R+t*zed R)^n * sign (reply k (zed R)) ∂uniform

def gain (k : Bool) (n j : ℕ) : ℚ := (n.choose j:ℚ) * mixed k j (n-j)

theorem test_expansion (k : Bool) (n : ℕ) (s t : ℝ) :
    test k n s t =
    ∑ j ∈ range (n+1), (gain k n j:ℝ) * s^j * t^(n-j) := by
  let c (j : ℕ) := (n.choose j:ℝ) * s^j * t^(n-j)
  have eq (R : Frame) :
      (s*east R+t*zed R)^n * sign (reply k (zed R)) =
      ∑ j ∈ range (n+1), c j*((east R)^j*alternating k (n-j) (zed R)) := by
    rw [add_pow,Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_pow,c,alternating]
    ring
  have hi (j : ℕ) := (mp_int j (alternating_int k (n-j))).const_mul (c j)
  unfold test
  simp_rw [eq]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,mixed_eval]
  unfold gain c
  push_cast
  ring

end
end N18.Interpolation.LabelLaw.Ball
