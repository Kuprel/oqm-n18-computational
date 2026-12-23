import N18.Radial.ChartMidVariance

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Limit

variable {k : ℕ}

theorem support (A : Affine) (v : Words 8) (flip : Bool) :
    Envelope.dir flip * ((A.offset v:ℝ) / ((unit:ℝ)*priceUnit)) +
      (rootUp (A.square v):ℝ) / ((unit:ℝ)*priceUnit) ≤ price (A.support v flip) := by
  let t : ℤ := if flip then -A.offset v else A.offset v
  have e : Envelope.dir flip * (A.offset v:ℝ) = t := by
    cases flip <;> simp [Envelope.dir,t]
  have b : A.support v flip = Fixed.up (t + rootUp (A.square v)) unit := by
    simp only [Affine.support,Fixed.up,Fixed.down,t,neg_add,sub_eq_add_neg]
  have p := Fixed.le_up (t + rootUp (A.square v)) unit_pos
  rw [← b,Int.cast_add] at p
  have u := unit_cast
  have r := price_pos
  rw [← mul_div_assoc,e,← add_div,price]
  field_simp
  exact p.trans_eq (mul_comm _ _)

theorem cone (T : Block 8 (k+1)) (v : Words 8) (flip : Bool) {C : ℤ}
    (e : (Affine.ofRows T).support v flip ≤ C) :
    Cone (Envelope.dir flip) (pull (shellReal T) (vector v)) (price C) := by
  let A := Affine.ofRows T
  have h := (support A v flip).trans (price_mono e)
  have d : 0 < (unit:ℝ)*priceUnit := mul_pos unit_cast price_pos
  have a := div_nonneg (rootUp_pos (A.square v)) d.le
  rw [Cone,offset,square]
  refine ⟨(le_add_of_nonneg_right a).trans h,?_⟩
  have p := pow_le_pow_left₀ a (le_sub_iff_add_le'.mpr h) 2
  rw [div_pow] at p
  exact (div_le_div_of_nonneg_right (rootUp_bound _) (sq_nonneg _)).trans p

end Limit

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
