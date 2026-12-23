import N18.Radial.ChartPeelBox

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Peel
open Tiny Mesh Bank Finset


open Fixed

namespace BoxData

theorem weight_ok {W : Window} {Q : Scenario} {R : Frame}
    (w : W.Holds Q.T R) (B : Tiny.Panel) :
    (B.strip Q.T).weight ≤ (panelWeight W B : ℝ) := by
  change (Dyadic.grid B.n (B.j+1) - Dyadic.grid B.n B.j) / Q.T.k ≤ _
  simp only [panelWeight,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,unitQ_real,
    Dyadic.grid,Nat.cast_add,Nat.cast_one]
  rw [← sub_div,add_sub_cancel_left,div_eq_mul_inv,mul_comm,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right w.ik.2 (by positivity)

def vector (v : Axis → ℚ) (i : Axis) := (v i : ℝ)

def upper (W : Window) (B : Tiny.Panel) (v : Axis → ℚ) :=
  ∑ i, caps W B i * max 0 (v i)

theorem upper_ok {W : Window} {Q : Scenario} {x : Table} {B : Tiny.Panel}
    (w : W.Holds Q.T x.1.1) (hR : Interior x.1.1)
    (e : x = Offers.tag B.ring.C.straight B.ring.b x.1.1) (v : Axis → ℚ) :
    bill mark (vector v) x ≤ (upper W B v : ℝ) := by
  simp only [bill,vector,upper,Rat.cast_sum,Rat.cast_mul,Rat.cast_max,Rat.cast_zero]
  refine sum_le_sum fun i _ => ?_
  have h := caps_ok (B := B) w hR e i
  exact (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (v i)) (mark_nn i x)).trans
    (mul_le_mul_of_nonneg_right h (le_max_left _ _))

def barrier (a o V l u : ℚ) : ℚ :=
  if V < a*(2*o) then l else max l (min u (V/a-o))

theorem barrier_ok (a o V l u : ℚ) :
    (barrier a o V l u : ℝ) = extent l u a o V := by
  simp only [barrier,extent,apply_ite Rat.cast,Rat.cast_min,Rat.cast_max,
    Rat.cast_sub,Rat.cast_div]
  split <;> rename_i h
  · rw [if_pos (by exact_mod_cast h)]
  · rw [if_neg (by exact_mod_cast h)]
end BoxData

end Chart.Peel
end
end N18.Interpolation.LabelLaw.Ball
