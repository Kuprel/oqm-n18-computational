import N18.Radial.ChartSeriesQuery

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


structure Table where
  pos : Tree
  neg : Tree
  odd : Bool

def reverse : Bool → Power.P → Power.P
  | _,[] => []
  | b,a::p => (if b then -a else a) :: reverse (!b) p

def flip (b : Bool) (x : ℝ) := if b then -x else x

theorem reverse_ok (b : Bool) (p : Power.P) (x : ℝ) :
    Power.val x (reverse b p) = flip b (Power.val (-x) p) := by
  induction p generalizing b with
  | nil => cases b <;> simp [flip,reverse,Power.val]
  | cons a p ih =>
    rw [reverse,Power.val,Power.val,ih]
    cases b <;> simp only [flip,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,
      if_true,Rat.cast_neg] <;> ring

namespace Table

def build (steps : List ℕ) (p : Power.P) :=
  let t := make steps p
  let q := reverse false p
  if q = p then Table.mk t t false
  else if q = Power.scale (-1) p then Table.mk t t true
  else Table.mk t (make steps q) false

def Correct (A : Table) (p : Power.P) := ∀ x ∈ Icc (0:ℝ) 1,
  A.pos.Fits x (Power.val x p) ∧ A.neg.Fits x (flip A.odd (Power.val (-x) p))

theorem build_ok (steps : List ℕ) (p : Power.P) : (build steps p).Correct p := by
  intro x hx
  have a := make_ok steps p hx
  have b : Power.val x (reverse false p) = Power.val (-x) p := reverse_ok false p x
  simp only [build]
  split
  · next h =>
    rw [← b,h]
    exact ⟨a,a⟩
  · split
    · next h =>
      rw [← b,h,Power.val_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul]
      refine ⟨a,?_⟩
      change (make steps p).Fits x (- -Power.val x p)
      rw [neg_neg]
      exact a
    · rw [← b]
      exact ⟨a,make_ok _ _ hx⟩

end Table
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
