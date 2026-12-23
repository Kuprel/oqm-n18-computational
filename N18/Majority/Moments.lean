import N18.Majority.Rectangle

/-! # Integrating the features of the selected set -/
noncomputable section
namespace N18.Majority
open Wheel Mean
open Harmonic (total total_eq total_add total_mul total_mul_left)

def complement (f : Test) : Test := fun x t => 1-f x t

theorem Admits.complement {q : Bool} {f : Test} (h : Admits q f) :
    Admits q (complement f) := by
  constructor
  · intro x t
    exact ⟨sub_nonneg.mpr (h.range x t).2,sub_le_self _ (h.range x t).1⟩
  · intro x t
    exact congrArg (1 - ·) (h.periodic x t)
  · intro a x t
    simp only [Majority.complement,h.mirror a]

theorem total_sub {α : Type} (xs : List α) (f g : α → ℝ) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs <;> simp [*,add_sub_add_comm]

theorem total_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℝ) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs fun x => f x y) := by
  induction xs with
  | nil =>
    simp only [Harmonic.total_nil,Harmonic.total_const,mul_zero]
  | cons x xs ih =>
    simp only [Harmonic.total_cons,ih,total_add]

variable {m n : ℕ} [NeZero m] [NeZero n]

def columnGrid (p : Hat) (j : Place) (i : CircleIx m) := features i j.2*p.hat j.1

theorem column_mean (m : ℕ) [NeZero m] (p : Hat) (j : Place) :
    equip (CircleIx m) (columnGrid p j) = p.hat j.1/4 := by
  unfold columnGrid
  rw [Mean.right,features_avg]
  ring

theorem split_cell {α : Type} {w : Window α} {z : α → ℝ}
    {q : Bool} {f : Test} (hw : w.Ok z) (hf : Admits q f)
    (hm : 500 ≤ m) (p : Hat) (j : Place) {c : ℝ} (hw' : p.weight = c*w.area) :
    p.weight * p.hat j.1 / 4 - portionVec p (fraction hm w z f) j =
    c * rowValue hm w z (complement f) (columnGrid p j) := by
  have ea : portionVec p (fraction hm w z f) j = c * rowValue hm w z f (columnGrid p j) := by
    rw [portionVec,hw',mul_assoc]
    rfl
  rw [ea,rowValue_eq hm hw hf,rowValue_eq hm hw hf.complement]
  have e (x : ℝ) :
      onCircle hm (complement f x) (columnGrid p j) =
        p.hat j.1/4 - onCircle hm (f x) (columnGrid p j) := by
    rw [show complement f x = fun t => 1-f x t from rfl]
    simp only [onCircle,Mean.sub,Mean.fixed,mul_sub,mul_one,column_mean]
  simp only [e,mul_sub,height.sub]
  rw [height.right,hw.mass,hw']
  unfold Window.area
  ring

namespace Design
variable (a : Design m n) {u : Selection}

def momentN (f : Test) : Vec := fun j =>
  height fun x => atHeight (windowsN a.g) northY x fun p => onCircle a.hm (f x) (columnGrid p.h j)
def momentF (k : Family) (f : Test) : Vec := fun j =>
  height fun x => atHeight (windowsF a.g) tripleY x fun p => onCircle a.hn (f x) (columnGrid (k.hat p) j)

omit [NeZero n] in
theorem inside_momentN (h : u.Ok) : a.inN u = a.momentN (complement u.north) := by
  funext j
  rw [inN,Pi.sub_apply,normN,reference,knotsN,total_map,outN,← total_sub,momentN]
  have f := rectangle a.hm a.routes.north h.north.complement (fun p => columnGrid p.h j)
  refine Eq.trans ?_ f
  refine total_eq _ fun w hw => ?_
  have b := a.routes.north.window hw
  have e := (area_north a.routes.weights hw b).area
  exact (split_cell b h.north a.hm w.point.h j (c:=1) (by rw [one_mul,e])).trans (one_mul _)

omit [NeZero m] in
theorem inside_momentF (h : u.Ok) (j : Place) :
    a.inF u j = total families fun k =>
      k.weight*a.momentF k (complement (u.partner k)) j := by
  rw [inF,Pi.sub_apply,normF,reference,knotsF,total_flat,outF,← total_sub]
  have g (k : Family) : a.momentF k (complement (u.partner k)) j =
      total (windowsF a.g) (fun w =>
        rowValue a.hn w tripleY (complement (u.partner k)) (columnGrid (k.hat w.point) j)) :=
    (rectangle a.hn a.routes.south (h.south k).complement (fun p => columnGrid (k.hat p) j)).symm
  simp only [g,← total_mul_left]
  rw [total_swap families]
  refine total_eq _ fun w hw => ?_
  rw [total_map,← total_sub]
  have b := a.routes.south.window hw
  exact total_eq _ fun k _ => split_cell b (h.south k) a.hn (k.hat w.point) j
    (k.area (area_triple a.routes.weights hw b))

#print axioms inside_momentF
end Design
end N18.Majority
