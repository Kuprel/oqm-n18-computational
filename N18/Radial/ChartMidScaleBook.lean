import N18.Radial.ChartMidAggregate
import N18.Radial.ChartMidExpenses

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Book

variable {k n : ℕ}

@[simp] theorem first_zero {α : Type} (x : α) (f : Fin n → α) :
    firstRow x f 0 = x := rfl

@[simp] theorem first_succ {α : Type} (x : α) (f : Fin n → α) (i : Fin n) :
    firstRow x f i.succ = f i := rfl

theorem prepend_eq (dual : Bool) (B : Block n (k+1)) :
    shellReal (prepend dual B) = augment dual (shellReal B) := by
  funext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases <;> cases dual <;> simp [shellReal,prepend,augment,head]
  | succ i => simp [shellReal,prepend,augment]

theorem together_eq (A : Fast.Pair → Ledger 89) :
    decode (together A) = Prices.sum4 (fun a b => decode (A (a,b))) := by
  simp only [together,decode_add,Prices.sum4]

def inflate (Q : Quad n) : Quad n :=
  ⟨fun i j => Q.K i j*zden,fun i => Q.b i*zden,Q.c*zden⟩

theorem inflate_compose (Q : Quad n) (V : Rect n k) :
    (inflate Q).compose V = inflate (Q.compose V) := by
  simp only [inflate,Quad.compose,Quad.mk.injEq]
  refine ⟨?_,?_,trivial⟩
  · funext i j
    simp only [Moment.image,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · funext i
    simp only [Moment.pull,Finset.sum_mul,mul_assoc]

theorem inflate_entry (Q : Quad (k+1)) (i j : Fin (k+1)) :
    (inflate Q).packed i j = Q.packed i j*zden := by
  simp only [inflate,Quad.packed,add_mul,ite_mul,zero_mul]

theorem den_mul (x : ℤ) : entry (x*zden) = entry x*zden := by
  rw [entry,entry,Int.cast_mul]
  ring

theorem orient_eq (dual : Bool) (z : Fin n → ℤ) (v : V n) (A : Ledger (n+1))
    (h : ∀ i, (z i:ℝ) = v i*zden) :
    decode (orient dual z A) = inflate ((decode A).orient dual v) := by
  have e (i : Fin (n+1)) : ((firstRow (0:ℤ) z i:ℤ):ℝ) = head 0 v i*zden := by
    cases i using Fin.cases <;> simp [head,h]
  have t (x y : ℤ) : entry (x*Ledger.den-y*zden) = (x:ℝ) - entry y*zden := by
    have d := den_pos
    simp only [entry,Int.cast_sub,Int.cast_mul]
    field_simp
  have u (x : ℤ) : entry (x+Ledger.den) = entry x + 1 := by
    have d := den_pos
    rw [entry,entry,Int.cast_add,add_div,div_self d.ne']
  cases dual <;> simp only [orient,decode,Ledger.K,inflate,Fast.cache_ok,Mat.save,
    Bool.false_eq_true,if_false,if_true,Quad.orient,Pi.sub_apply,den_mul,u,t,e,sub_mul]

end Book

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
