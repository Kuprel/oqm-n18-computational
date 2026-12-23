import N18.Radial.ChartMidOffset

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Whole

variable {k m : ℕ} (w : Site) (F : Factor k m) (dual : Bool) (t η : ℚ)

theorem affine_round (a : ℤ) (Y : Block m (k+1)) :
    let X := Mat.read (Aggregate.move a (Mat.read F.U) (Mat.read F.D) Y)
    let B := Mat.read (priceI (start (data w) F dual t) X)
    ∀ i j, |(split w F).affine dual total t (price a) (shellReal Y) i j -
      shellReal B i j| ≤ price 1 := by
  intro X B i j
  have e : Book.doubled X = (split w F).response (price a) (shellReal Y) :=
    Book.move_eq rfl rfl a Y
  have z : (driftQ (start (data w) F dual t) i j:ℝ) =
      head ((split w F).offset dual total t i) 0 j := by
    cases j using Fin.cases <;> simp [driftQ,head,start_offset]
  have y := floor_close ((X i j:ℚ)/priceUnit^2 + driftQ (start (data w) F dual t) i j)
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_intCast,Rat.cast_intCast,z] at y
  rw [Split.affine,shift,← e]
  simpa only [B,priceI,Mat.read_save,shellReal,Book.doubled] using y

theorem threshold_le (a d : ℤ) (k : ℕ) :
    (threshold (start (data w) F dual t) η k a d:ℝ) ≤
      ((split w F).base t + (price a*price a - price d*price d)/2 - (marginQ η:ℝ) -
      16*((k+1:ℝ)*price 1))*normDen := by
  unfold threshold
  have r (x : ℚ) : ((⌊x⌋:ℤ):ℝ) ≤ (x:ℝ) := by exact_mod_cast Int.floor_le x
  refine (r _).trans_eq ?_
  push_cast
  rw [start_base]
  norm_num [marginQ,price,sq]

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
