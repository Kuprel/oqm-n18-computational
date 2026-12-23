import N18.Majority.Proposals

/-! # Recovering exactly the pair mass used in the symmetric cut estimate -/
noncomputable section
namespace N18.Majority
open Harmonic (total total_eq total_mul_left total_sum total_mul)
variable {f : Token → ℝ} {g : Spec} {v : Model}

theorem EvenLabel.north (e : EvenLabel f) (x θ : ℝ) :
    onFace f .north x (-θ) = onFace f .north x θ :=
  e (.north,x,θ)

theorem EvenLabel.rectangle (e : EvenLabel f) (r : Proposal) :
    rectangleTest f (reflectBoth r) = rectangleTest f r :=
  congrArg₂ (·*·) (e r.1) (e r.2)

theorem offerBlock_even (e : EvenLabel f) (v : Model) (s : Bool) (L M : ProfileAt) (k : Face) :
    offerBlock v s L M k.mirror (rectangleTest f) = offerBlock v s L M k (rectangleTest f) := by
  rw [← offerBlock_reflect]
  simp only [e.rectangle]

theorem offerBlock_fold (e : EvenLabel f) (v : Model) (s : Bool) (L M : ProfileAt) (k : Face) :
    offerBlock v s L M k (rectangleTest f) = joint (v.full s)
      (restrictTo (display L) (onFace f .north)) (restrictTo (display M) (onFace f k)) :=
  density_fold v s L M (onFace f .north) (onFace f k) e.north

theorem joint_total {α : Type} (ps : List α) (k : Kernel) (a : Vec)
    (w : α → ℝ) (b : α → Vec) :
    joint k a (fun j => total ps (fun p => w p*b p j)) =
      total ps (fun p => w p * joint k a (b p)) := by
  simp only [joint,← total_mul_left,Finset.mul_sum,total_sum]
  refine total_eq _ fun _ _ => Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  exact mul_left_comm ..

theorem offers_fold (g : Spec) (v : Model) (e : EvenLabel f) :
    offers g v (rectangleTest f) = main v (realN g (outsideOf f)) (realF g (outsideOf f)) := by
  rw [offers_eq,main]
  unfold realF
  rw [joint_total families _ _ Family.weight
    (fun k => restrictTo (partnerRaster g k) (complement ((outsideOf f).partner k)))]
  simp only [offersN,offersF,offerBlock_even e,offerBlock_fold e,realN,
    outsideOf,complement_twice,north_view,partner_view]
  refine congrArg₂ (·+·) rfl (total_eq _ fun k _ => ?_)
  ring

variable {m n : ℕ} {a : Design m n} {c s : ℝ}
namespace Corridor
variable (o : Corridor a c s)

theorem folded (e : EvenLabel f) :
    o.jointLaw (rectangleTest f) = o.enclosed (outsideOf f) := by
  rw [jointLaw_eq,offers_fold _ _ e,offers_fold _ _ e]
  rfl

variable [NeZero m] [NeZero n]
theorem normalized : o.jointLaw (fun _ => 1) = 1 := by
  let f : Token → ℝ := fun _ => 1
  have E : EvenLabel f := fun _ => rfl
  have h := regular_one.admits E
  have zero (k : Face) : complement (onFace f k) = fun _ _ => 0 := by
    funext x θ
    simp [complement,onFace,f]
  have L : a.inN (outsideOf f) = normN a.g := by
    funext j
    simp only [Design.inN,Pi.sub_apply,Design.outN,portionVec,Design.shareN,fraction,
      outsideOf,zero,Mean.fixed,Window.pick,mul_zero,zero_div,
      Harmonic.total_const,sub_zero]
  have R : a.inF (outsideOf f) = normF a.g := by
    funext j
    simp only [Design.inF,Pi.sub_apply,Design.outF,portionVec,Design.shareF,fraction,
      outsideOf,zero,Mean.fixed,Window.pick,mul_zero,zero_div,
      Harmonic.total_const,sub_zero]
  have k (v : Vertex) (hv : Calibrated a.g v) :
      main v.law (realN a.g (outsideOf f)) (realF a.g (outsideOf f)) = 1 := by
    rw [← a.exact_pair h v,Design.confined,L,R,hv.total]
  have F : (fun _ : Proposal => (1:ℝ)) = rectangleTest f := by funext r; simp [rectangleTest,f]
  rw [F,o.folded E,enclosed,k o.l o.left.calibrated,k o.r o.right.calibrated,o.mix.u.same]

#print axioms normalized
end Corridor
end N18.Majority
