import N18.Radial.ChartTinyDeltaMoor
import N18.Radial.ChartTinyDeltaPortSum

namespace N18.Radial.TinyNative.Delta.Moor
open Quick Current N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)
open Port (Line)

set_option maxHeartbeats 500000

theorem price_eq (p : Piece) (f : Line) :
    Port.price p.part.y f = f.offset + (if f.slope < 0 then p.lo else p.hi)*f.slope := by
  unfold Port.price
  split
  · next h => rw [h,mul_zero,add_zero]
  rfl

theorem Trio.bill_add (a b : Trio) (f : Line) :
    (a.add b).bill f = a.bill f + b.bill f := by
  simp only [bill,add]
  split <;> ring

theorem Trio.bill_times (a : Trio) (x : ℤ) (f : Line) :
    (a.times x).bill f = x*a.bill f := by
  simp only [bill,times]
  split <;> ring

theorem Knot.pay_add (a b : Knot) (d : ℕ) (f g : Line) (s : Bool) :
    (a.add b).pay d f g s = a.pay d f g s + b.pay d f g s := by
  cases s <;> simp [pay,add,Trio.bill_add] <;> ring

theorem Knot.pay_zero (d : ℕ) (f g : Line) (s : Bool) :
    Knot.zero.pay d f g s = 0 := by
  cases s <;> simp [pay,zero,Trio.bill]

theorem Piece.knot_full (p : Piece) (j : Fin 3) (f : Line) :
    (p.knot j).full.bill f = Port.price p.part.y f * p.part.mass.get j := by
  simp only [knot,Trio.bill,price_eq]
  split <;> ring

theorem Piece.knot_pay (p : Piece) (j : Fin 3) (d : ℕ) (f g : Line) (s : Bool) :
    (p.knot j).pay d f g s = 2 * (Port.price p.part.y g*d +
      (if s then p.left else p.right)*(Port.price p.part.y f-Port.price p.part.y g)) *
      p.part.mass.get j := by
  have hl : (p.knot j).left = (p.knot j).full.times p.left := rfl
  have hr : (p.knot j).right = (p.knot j).full.times p.right := rfl
  cases s <;> simp [Knot.pay,hl,hr,Trio.bill_times,Piece.knot_full] <;> ring

theorem two_formula (d : ℕ) {e x a y b : ℤ} (h : b ≤ a) (h₁ : 0 ≤ b) (h₂ : a ≤ e)
    (hx : 0 ≤ x ∧ x ≤ d) :
    max 0 (Port.two d e x a y b) = b*d+x*(a-b) := by
  simp only [Port.two,min_eq_right h₂,min_eq_right h,max_eq_right (h₁.trans h),
    max_eq_left h,Port.cut_eq,sub_self,mul_zero,add_zero]
  have h₃ : 0 ≤ a-b := sub_nonneg.mpr h
  have h₄ : b*d+x*(a-b) ≤ a*d := by
    have := mul_le_mul_of_nonneg_right hx.2 h₃
    linarith
  rw [min_eq_right h₄,max_eq_right
    (add_nonneg (mul_nonneg h₁ (Nat.cast_nonneg d)) (mul_nonneg hx.1 h₃))]

theorem two_swap (d : ℕ) (e x a y b : ℤ) :
    Port.two d e x a y b = Port.two d e y b x a := by
  simp only [Port.two,min_right_comm e a b,max_right_comm (0:ℤ) a b]
  rw [add_comm (Port.cut x _ _)]

end N18.Radial.TinyNative.Delta.Moor
