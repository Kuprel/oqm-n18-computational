import N18.Radial.ChartMidPullback
import N18.Radial.ChartMidIntegrate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Book

theorem den_pos : (0:ℝ) < Ledger.den := by
  norm_num [Ledger.den,unit,priceDen,priceUnit]

theorem outer_pos : (0:ℝ) < Ledger.outerDen := by
  have h := price_pos
  have e := den_pos
  rw [Ledger.outerDen,Int.cast_mul,Int.cast_mul]
  positivity

variable {m n : ℕ} (P : Ledger n) (U : Block n m)

theorem square (i j : Fin m) :
    image (decode P).K (shellReal U) i j * Ledger.outerDen =
      ∑ r, (U r i:ℝ) * ∑ s, (P.K r s:ℝ) * U s j := by
  simp only [Moment.image,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  have hw := price_pos
  have hd := den_pos
  simp only [shellReal,price,decode,entry,Ledger.outerDen,Int.cast_mul]
  field_simp

theorem line (j : Fin m) :
    Moment.pull (shellReal U) (decode P).b j * Ledger.outerDen =
      (priceUnit:ℝ) * ∑ r, (U r j:ℝ) * P.vec.get r := by
  simp only [Moment.pull,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  have hw := price_pos
  have hd := den_pos
  simp only [shellReal,price,decode,entry,Ledger.outerDen,Int.cast_mul]
  field_simp

theorem const :
    (decode P).c * Ledger.outerDen = (P.base:ℝ) * priceUnit * priceUnit := by
  have hd := den_pos
  simp only [decode,entry,Ledger.outerDen,Int.cast_mul]
  field_simp

theorem pullback {k : ℕ} (B : Block n (k+1)) (i j : Fin (k+1)) :
    ((decode P).compose (shellReal B)).packed i j * Ledger.outerDen = (P.project B i j:ℝ) := by
  simp only [Quad.packed,Quad.compose,add_mul,ite_mul,zero_mul,square,line,const,
    Ledger.project,materialize_eq,Fast.cache_ok,sumI_eq,Int.cast_add,Int.cast_sum,
    Int.cast_mul,Int.cast_ite,Int.cast_zero]

theorem ceiling {k : ℕ} {P : Ledger n} {B : Block n (k+1)} {q : ℝ} {b t : ℤ}
    (h : (b:ℝ) ≤ q * Ledger.outerDen) (w : Pivot.upper (P.project B) b t) :
    ((decode P).compose (shellReal B)).Ceiling q :=
  ⟨P.project B, Ledger.outerDen,b,t,outer_pos,pullback P B,h,w⟩

end Book

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
