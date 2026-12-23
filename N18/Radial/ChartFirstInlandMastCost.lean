import N18.Radial.ChartFirstInlandMast
import N18.Radial.ChartFirstInlandKetchProof
import N18.Radial.ChartTinyArchCut

namespace N18.Radial.TinyNative.Delta.Quick.Mast
open N18.Radial.Fast N18.Radial.Fast.ShortProduct
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (rat_zero rat_strict radix_q)

set_option maxHeartbeats 780000
set_option maxRecDepth 8192

theorem squeeze_eq (f z : Word) : squeeze (Glint.ratios f z) = ratios f z := rfl

theorem cost_eq (r : Factor) (A : Arc) (j : Fin 3) : cost r A j = factorCost r A j := by
  fin_cases j <;> simp only [cost,factorCost,Bolt.mul_eq,ShortProduct.mul_eq,Word.subB_eq,Word.sumB_eq] <;> rfl

def amount (r : Factor) (A : Arc) (k e : Word) (j : Fin 3) :=
  max 0 (rat (((factorCost r A j).prod k).prod e).b)

theorem top_eq (r : Factor) (A : Arc) (k e : Word) (j : Fin 3) :
    rat (top r A k e j) = amount r A k e j := by
  simp only [top,amount,cost_eq,Bolt.mul_eq,ShortProduct.mul_eq,rat_strict.monotone.map_max,rat_zero]

theorem plain (i : ℤ) : up (rat i) = i := by
  have hr : (Word.unit:ℚ) ≠ 0 := ne_of_gt radix_q
  rw [up,down,radix,rat,neg_mul,div_mul_cancel₀ _ hr]
  rw [← Int.cast_neg]
  change -⌊((-i : ℤ) : ℚ)⌋ = i
  rw [Int.floor_intCast,neg_neg]

theorem cap_eq (q : ℚ) (i : ℤ) : cap q i = up (q/2*rat i) := by
  have hr : (Word.unit:ℚ) ≠ 0 := ne_of_gt radix_q
  have h : -(q/2*((i:ℚ)/Word.unit))*Word.unit = -(q/2*i) := by
    rw [neg_mul,mul_assoc,div_mul_cancel₀ _ hr]
  rw [cap,up,down,radix,rat,h,
    show 2*(q.den:ℤ) = ((2*q.den:ℕ):ℤ) by simp,
    ← Rat.floor_intCast_div_natCast]
  apply congrArg Neg.neg
  apply congrArg Int.floor
  push_cast
  rw [show -((q.num:ℚ)) * i / (2*q.den) = -(((q.num:ℚ)/q.den)/2*i) by ring,
    Rat.num_div_den]

theorem top_zero (r : Factor) (A : Arc) (k e : Word) :
    top (squeeze r) A k e 0 = top r A k e 0 := by
  have h : cost (squeeze r) A 0 = cost r A 0 := by
    simp only [cost,squeeze]
  unfold top
  rw [h]

theorem third (r : Factor) (A : Arc) (k e : Word) :
    (if Word.unit < r.lo then min (top (squeeze r) A k e 2) (top r A k e 2)
      else top (squeeze r) A k e 2) =
    min (top (squeeze r) A k e 2) (top r A k e 2) := by
  split
  · rfl
  next h =>
    have hs : squeeze r = r := by rw [squeeze,min_eq_right (le_of_not_gt h)]
    rw [hs,min_self]

end N18.Radial.TinyNative.Delta.Quick.Mast
