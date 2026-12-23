import N18.Radial.ChartFactor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open Phase N18.Interpolation.LabelLaw.Ball.Offers

structure Coeff where
  same : ℚ
  diff : ℚ
  linear : ℚ
  square : ℚ

namespace Coeff

def plus (x y : Coeff) : Coeff :=
  ⟨x.same+y.same,x.diff+y.diff,x.linear+y.linear,x.square+y.square⟩

def zero : Coeff := ⟨0,0,0,0⟩

def fromPair (k : Bool) (q : Patch) : Coeff :=
  if k then ⟨2*q.a,2*q.b,q.c/4,q.c/2⟩ else ⟨2*q.a,2*q.b,q.c,0⟩

def eval (x : Coeff) (i j : Slot) : ℝ :=
  (if i.1 = j.1 then (x.same : ℝ) else x.diff) +
    x.linear * linearSlot i.2 j.2 + x.square * squareSlot i.2 j.2

theorem eval_plus (x y : Coeff) (i j : Slot) :
    (x.plus y).eval i j = x.eval i j + y.eval i j := by
  simp only [eval,plus,Rat.cast_add]
  split <;> ring

theorem eval_zero (i j : Slot) : zero.eval i j = 0 := by simp [zero,eval]

theorem eval_pair (k : Bool) (q : Patch) (i j : Slot) :
    (fromPair k q).eval i j = Phase.cell k q.a q.b q.c i j := by
  cases k <;> simp [eval,fromPair,Phase.cell,extra]
  ring

end Coeff

def locate (k : Bool) (q : Patch) (i j : Fin 22) : Coeff :=
  if i = index (left q) ∧ j = index (right q) then Coeff.fromPair k q else Coeff.zero

def lookup (k : Bool) (i j : Fin 22) : List Patch → Coeff
  | [] => Coeff.zero
  | q::ps => (locate k q i j).plus (lookup k i j ps)

theorem lookup_eq (k : Bool) (i j : Axis) (ps : List Patch) :
    (lookup k i.1 j.1 ps).eval i.2 j.2 = rates k ps i j := by
  induction ps with
  | nil => exact Coeff.eval_zero _ _
  | cons q ps ih =>
    rw [lookup,Coeff.eval_plus,ih,rates]
    simp only [Pi.add_apply,single,locate]
    split <;> simp only [Coeff.eval_pair,Coeff.eval_zero]

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
