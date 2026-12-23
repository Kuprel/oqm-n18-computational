import N18.Radial.ChartMidKernels
import N18.Radial.ChartMidFactor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Whole

variable {k m : ℕ}

def data (w : Site) : Geometry :=
  ⟨K w,Mat.save G,Fast.cache z,Fast.cache q⟩

def split (w : Site) (F : Factor k m) : Split 88 k m :=
  ⟨fun i j => real (Mat.read (K w) i j),shellReal (Mat.read F.U),shellReal (Mat.read F.D),
   qVec,fun i => price (F.l.get i),fun i => price (F.b.get i),price F.p⟩

theorem mag_cast (x : ℤ) : (mag x:ℝ) = |(x:ℝ)| := by
  unfold mag
  split
  · rename_i h
    rw [Int.cast_neg,abs_of_neg (show (x:ℝ) < 0 by exact_mod_cast h)]
  · rename_i h
    rw [abs_of_nonneg (show (0:ℝ) ≤ x by exact_mod_cast le_of_not_gt h)]

theorem gram_words (X : Block 88 k) (i j : Fin 88) :
    ((sumI fun a => X i a * X j a:ℤ):ℝ) =
      Moment.gram (shellReal X) i j*(priceUnit:ℝ)^2 := by
  simp only [sumI_eq,Int.cast_sum,Int.cast_mul,Moment.gram,Shells.inner,Finset.sum_mul,shellReal,price]
  exact sum_congr rfl fun _ _ => by norm_num [priceUnit]; ring

theorem mismatch_eq (w : Site) (F : Factor k m) (i j : Fin 88) :
    let A := split w F
    (F.mismatch (data w) i j:ℝ) =
      (A.K i j - model A.U A.D A.q A.l i j)*((priceUnit:ℝ)^2*qden) := by
  simp only [Factor.mismatch,data,Fast.cache_ok,Int.cast_sub,Int.cast_mul,Int.cast_add,
    q_eq,gram_words,split,model]
  norm_num [real,price,priceUnit,unit,qden]
  ring

def tolerance : ℝ := 1/100000000000

theorem good_model (w : Site) (F : Factor k m) (h : F.okay (data w)) :
    let A := split w F
    l1 A.b ≤ 16 ∧ ∀ i j, |A.K i j - model A.U A.D A.q A.l i j| ≤ tolerance := by
  obtain ⟨hb,hu⟩ := of_decide_eq_true h
  refine ⟨?_,?_⟩
  · have e := price_mono hb
    simp only [price,sumI_eq,Int.cast_sum,mag_cast,Finset.sum_div] at e
    norm_num [l1,split,price,priceUnit,abs_div] at e ⊢
    exact e
  · intro i j
    have e := Int.cast_le (R:=ℝ) |>.mpr (hu i j)
    simp only [Int.cast_mul,Int.cast_pow,mag_cast,mismatch_eq,abs_mul,
      Int.cast_ofNat] at e
    norm_num [priceUnit,qden] at e
    unfold tolerance
    linarith only [e]

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
